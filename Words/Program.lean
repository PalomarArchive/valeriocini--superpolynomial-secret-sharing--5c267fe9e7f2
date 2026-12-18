module

public import Words.Request

@[expose] public section

/-! Generating the whole message array, in any order refining the row
order. Later samplers use fresh copies of the earlier selected messages.
The induction preserves the two estimates at every previously processed
party, including on the corresponding outer-letter event. -/

noncomputable section
namespace Secrets
open Finset Shannon Conditional
open scoped Classical

variable {Ω : Type} {W : Words} {D : Dealer Ω W.Party}

structure Instructions (W : Words) {Ω : Type} (D : Dealer Ω W.Party) where
  S : Obs Ω
  K : W.Party → Obs Ω
  Y : W.Party → W.Party → Obs Ω
  T : W.Party → Query Ω W.Party
  event : W.Party → Finset Ω
  rank : W.Party → ℕ
  earlier : ∀ i x j, j ∈ (T i).use x → rank j < rank i
  input_eq : ∀ i, D.input i = vec (Y i) ⊔ K i
  valid : ∀ i, event i ⊆ D.s
  side : ∀ i, (T i).inputs D ≤ D.full

lemma project_budget {α Ξ : Type} [Fintype α] {p : Ω → ℝ} {q : Ξ → ℝ}
    {s : Finset Ω} {t : Finset Ξ} {f : Ξ → Ω} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hm : Maps q t p s f) {Y : α → Obs Ω} {K : Obs Ω} {d : ℝ} (h : (finite hp s).Budget Y K d) :
    (finite hq t).Budget (fun i => pull f (Y i)) (pull f K) d := by
  intro j
  have hj := hm.projected_I hp hq (Y j) (joinOn Y {j}ᶜ) K
  rw [pull_join] at hj
  exact hj.trans_le (h j)

namespace Instructions
variable (b : Instructions W D) (e : Experiment D)

def before (i : W.Party) (q : W.Seed) :=
  e.request (b.T i) ⊔ e.old (joinOn (b.Y i) (W.word q) ⊔ b.K i)
def after (i : W.Party) (q : W.Seed) :=
  e.M i ⊔ (e.request (b.T i) ⊔ e.old (joinOn (b.Y i) (W.word q)ᶜ ⊔ b.K i))
def initialLoss (i : W.Party) (q : W.Seed) :=
  (e.law (b.event i)).C (e.old b.S) (b.before e i q)
def finalLoss (i : W.Party) (q : W.Seed) :=
  (e.law (b.event i)).C (e.old b.S) (b.after e i q)
def info (i : W.Party) (q : W.Seed) :=
  (e.law (b.event i)).I (e.M i) (e.old (vec (b.Y i)))
    (e.old (joinOn (b.Y i) (W.word q)ᶜ ⊔ b.K i))

def Good (m : ℕ) (ε B d η : ℝ) (i : W.Party) :=
  let h := (finite D.hp (b.event i)).C b.S (b.K i)
  (avg (b.finalLoss e i) ≤ avg (b.initialLoss e i) + ε*(h+(d/m+η)/B)) ∧
  (avg (b.info e i) ≤ m*(h + (Fintype.card W.I : ℝ)*η))

structure Ready (i : W.Party) (d η : ℝ) : Prop where
  cover : Append.Covers D.s (b.event i) (D.input i)
  nonneg : 0 ≤ d
  nonneg' : 0 ≤ η
  budget : (finite D.hp (b.event i)).Budget (b.Y i) (b.K i) d
  leakage : Leakage (finite D.hp (b.event i)) (b.Y i) (b.K i) ((b.T i).inputs D) η

variable {m : ℕ} (r : Fin m) (i : W.Party)
    (c : Append.Covers D.s (b.event i) (D.input i))

def write : Experiment D := e.add i (b.event i) (b.valid i) c r (e.old b.S) (e.request (b.T i))

lemma old_write (A : Obs Ω) :
    (b.write e r i c).old A = atIdx r (e.old A) := rfl

lemma msg_write (j : W.Party) (h : j ≠ i) :
    (b.write e r i c).M j = atIdx r (e.M j) := by
  simp only [write,Experiment.add,h,↓reduceIte,atIdx]

lemma request_write (j : W.Party) (h : b.rank j ≤ b.rank i) :
    (b.write e r i c).request (b.T j) = atIdx r (e.request (b.T j)) := by
  let a := b.write e r i c
  apply Setoid.ext
  intro x y
  change same (a.request (b.T j)) x y ↔ same (e.request (b.T j)) (x r) (y r)
  simp only [Experiment.request,same_sup,same_choose,Function.comp_apply,same_join]
  have hx : a.f x = e.f (x r) := rfl
  have hy : a.f y = e.f (y r) := rfl
  rw [hx,hy]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun k => imp_congr_right fun hk => ?_))
  have hk' : k ≠ i := fun he => (b.earlier j _ k hk).not_ge (he.symm ▸ h)
  rw [show a.M k = _ from b.msg_write e r i c k hk']
  rfl

lemma prior (v : Finset Ω) (A B : Obs e.State) :
    ((b.write e r i c).law v).C (atIdx r A) (atIdx r B) = (e.law v).C A B :=
  (e.prior i _ (b.valid i) c r (e.old b.S) (e.request (b.T i)) v).projected
    e.hq (b.write e r i c).hq A B

lemma keeps {j : W.Party} (hne : j ≠ i) (h : b.rank j ≤ b.rank i) {ε B d η : ℝ}
    (g : b.Good e m ε B d η j) :
    b.Good (b.write e r i c) m ε B d η j := by
  have es (q : W.Seed) : b.initialLoss (b.write e r i c) j q = b.initialLoss e j q := by
    rw [initialLoss,before,b.old_write,b.request_write e r i c j h,b.old_write]
    exact b.prior e r i c _ _ (b.before e j q)
  have et (q : W.Seed) : b.finalLoss (b.write e r i c) j q = b.finalLoss e j q := by
    rw [finalLoss,after,b.old_write,b.msg_write e r i c j hne,
      b.request_write e r i c j h,b.old_write]
    exact b.prior e r i c _ _ (b.after e j q)
  have ei (q : W.Seed) : b.info (b.write e r i c) j q = b.info e j q := by
    rw [info,b.msg_write e r i c j hne,b.old_write,b.old_write]
    unfold Entropy.I
    rw [b.prior e r i c,info]
    unfold Entropy.I
    exact congrArg (_ - ·) (b.prior e r i c _ _ (e.old (vec (b.Y j)) ⊔
      e.old (joinOn (b.Y j) (W.word q)ᶜ ⊔ b.K j)))
  rw [Good,funext es,funext et,funext ei]
  exact g

lemma input (i : W.Party) : e.old (D.input i) = vec (e.old ∘ b.Y i) ⊔ e.old (b.K i) := by
  rw [b.input_eq,Experiment.old,pull_sup,vec,pull_join]; rfl

set_option maxHeartbeats 800000 in
lemma writes {ε B d η : ℝ} (he : 0 ≤ ε) (hb : 0 < B) (ih : Universal W ε B)
    (g : b.Ready i d η) :
    b.Good (b.write e r i g.cover) m ε B d η i := by
  let v := b.event i
  let a := b.write e r i g.cover
  let U := e.old ∘ b.Y i
  let K := e.old (b.K i)
  let S := e.old b.S
  let T := e.request (b.T i)
  let M := message (copiesOf m S) (copiesOf m T) r
  let E := model e.hq (e.onSet v) (vec U ⊔ K) r
  have hB := b.input_eq i ▸ D.reads i
  have hK : b.K i ≤ D.full := le_sup_right.trans hB
  have hY (j) : b.Y i j ≤ D.full := (le_vec _ j).trans (le_sup_left.trans hB)
  have ht := e.leakage (b.T i) v (b.valid i) (b.K i) (b.Y i) η hK hY (b.side i) g.leakage
  have hm := e.proj.restrict v (b.valid i)
  have hu : (e.law v).Budget U K d := project_budget D.hp e.hq hm g.budget
  have aux := lemma_four e.hq (e.onSet v) r U K S T g.nonneg g.nonneg' he hb ih hu ht
  have ch (A B : Obs (Fin m → e.State)) : (a.law v).C A B = E.C A B := by
    have hh := e.selected i v (b.valid i) g.cover r S T A B
    rw [b.input] at hh
    exact hh
  have em : a.M i = M := by simp only [a,write,Experiment.add,↓reduceIte,M,S,T]
  have eq (L : Finset W.Party) :
      splitView U K T L = T ⊔ e.old (joinOn (b.Y i) L ⊔ b.K i) := by
    rw [splitView,sup_left_comm,Experiment.old,pull_sup,pull_join]; rfl
  have hh : (e.law v).C S K = (finite D.hp v).C b.S (b.K i) := hm.projected D.hp e.hq _ _
  have ea (q : W.Seed) : b.initialLoss a i q = (e.law v).C S (splitView U K T (W.word q)) := by
    rw [initialLoss,before,eq]
    unfold a
    rw [b.old_write,b.request_write e r i _ i le_rfl,b.old_write]
    exact b.prior e r i g.cover v S (T ⊔ e.old (joinOn (b.Y i) (W.word q) ⊔ b.K i))
  have ef (q : W.Seed) : b.finalLoss a i q = E.C (atIdx r S)
      (M ⊔ atIdx r (splitView U K T (W.word q)ᶜ)) := by
    rw [finalLoss,after,eq,em]
    unfold a
    rw [b.old_write,b.request_write e r i _ i le_rfl,b.old_write]
    exact ch (atIdx r S) (M ⊔ atIdx r (T ⊔ e.old (joinOn (b.Y i) (W.word q)ᶜ ⊔ b.K i)))
  have ei (q : W.Seed) : b.info a i q = E.I M (atIdx r (vec U))
      (atIdx r (joinOn U (W.word q)ᶜ ⊔ K)) := by
    have eu (L : Finset W.Party) : joinOn U L = e.old (joinOn (b.Y i) L) := (pull_join ..).symm
    rw [info,em]
    unfold Entropy.I
    rw [show vec U = e.old (vec (b.Y i)) from eu _,eu]
    change (a.law v).C M _ - (a.law v).C M _ = _
    exact congrArg₂ (· - ·) (ch _ _) (ch _ _)
  change b.Good a m ε B d η i
  rw [Good,funext ef,funext ea,funext ei]
  rw [show (finite D.hp (b.event i)).C b.S (b.K i) = (e.law v).C S K from hh.symm]
  exact aux


theorem generate (r : Fin m) {ε B : ℝ} (he : 0 ≤ ε) (hb : 0 < B) (ih : Universal W ε B)
    (d η : W.Party → ℝ) (u : Finset W.Party)
    (h : ∀ i ∈ u, b.Ready i (d i) (η i)) :
    ∃ a : Experiment D, (∀ i ∈ u, b.Good a m ε B (d i) (η i) i) ∧
      ∀ i ∉ u, a.M i = ⊥ := by
  induction u using Finset.strongInductionOn with
  | _ u rec =>
    by_cases hn : u.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image u b.rank hn
      obtain ⟨a,ha,hout⟩ := rec (u.erase i) (erase_ssubset hi)
        (fun j hj => h j (mem_erase.mp hj).2)
      refine ⟨b.write a r i (h i hi).cover,?_,?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j; exact b.writes a r i he hb ih (h i hi)
        exact b.keeps a r i _ hji (hmax j hj) (ha _ (mem_erase.mpr ⟨hji,hj⟩))
      · intro j hj
        rw [b.msg_write a r i _ j (fun e => hj (e.symm ▸ hi)),
          hout j (fun hj' => hj (mem_erase.mp hj').2)]
        rfl
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨Experiment.initial D,by simp,fun _ _ => rfl⟩
end Instructions
end Secrets
