module

public import Words.Coins

@[expose] public section

/-! The two inspections of row i, on the event that the chosen letter
is a. Only the data and the coins enter the hypotheses below. -/
noncomputable section
namespace Secrets.Instructions
open Finset Shannon
open scoped Classical

variable {Ω : Type} {W : Words} {D : Dealer Ω W.Party}
variable (b : Instructions W D) (i : W.Party)

def seen (q : W.Seed) := joinOn (b.Y i) (W.word q) ⊔ b.K i
def hidden (q : W.Seed) := joinOn (b.Y i) (W.word q)ᶜ ⊔ b.K i

lemma limited (s : Finset W.Party) : joinOn (b.Y i) s ⊔ b.K i ≤ D.input i := by
  rw [b.input_eq]
  exact sup_le_sup (join_mono (subset_univ _)) le_rfl

structure Blind (f : Ω → W.Seed) where
  context : Obs Ω
  all : context ≤ D.full
  coin : observe f ≤ D.full
  secret : b.S ≤ context
  input : D.input i ≤ context
  side : (b.T i).side ≤ context
  use : observe (b.T i).use ≤ context
  past : ∀ j, b.rank j < b.rank i → D.input j ≤ context
  independent : (finite D.hp (b.event i)).I context (observe f) ⊥ = 0
  fair : Fair D.p (b.event i) f

structure Compare (pre post : Query Ω W.Party) where
  Q : Ω → W.Seed
  V : Ω → W.Seed
  left : b.Blind i Q
  right : b.Blind i V
  preUse : ∀ x ∈ b.event i, pre.use x = (b.T i).use x
  postUse : ∀ x ∈ b.event i, post.use x = insert i ((b.T i).use x)
  reveal : Reads (b.event i) pre.side (chooseObs Q fun q => (b.T i).side ⊔ b.seen i q)
  recover : Reads (b.event i) (chooseObs V fun q => (b.T i).side ⊔ b.hidden i q) post.side
  pastUse : ∀ x, i ∉ (b.T i).use x

variable (e : Experiment D) {f : Ω → W.Seed}

namespace Blind
variable {b i} (h : b.Blind i f)

def used (b : Instructions W D) (i : W.Party) := insert i (univ.filter fun j => b.rank j < b.rank i)

def full (h : b.Blind i f) (e : Experiment D) := joinOn e.M (used b i) ⊔ e.old h.context

lemma independent_full (h : b.Blind i f) (e : Experiment D) :
    (e.law (b.event i)).I (h.full e) (observe (f ∘ e.f)) ⊥ = 0 := by
  apply e.independent (b.valid i) _ h.context (observe f) h.all h.coin _ h.independent
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact h.input
  exact h.past j (mem_filter.mp hj).2

lemma prior (h : b.Blind i f) (e : Experiment D) : e.request (b.T i) ≤ h.full e :=
  e.request_le _ _ _ h.side h.use (fun x j hj =>
    mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,b.earlier i x j hj⟩))

lemma now (h : b.Blind i f) (e : Experiment D) : e.M i ≤ h.full e :=
  le_sup_of_le_left (part_le (mem_insert_self ..))

lemma sub (h : b.Blind i f) (e : Experiment D) {A : Obs Ω} (ha : A ≤ h.context) :
    e.old A ≤ h.full e := le_sup_of_le_right (pull_mono _ ha)

lemma uniform (h : b.Blind i f) (e : Experiment D) :
    Fair e.q (e.onSet (b.event i)) (f ∘ e.f) :=
  h.fair.lift (e.proj.restrict _ (b.valid i))

lemma select_before (h : b.Blind i f) (e : Experiment D) :
    (e.law (b.event i)).C (e.old b.S) (chooseObs (f ∘ e.f) (b.before e i)) =
    avg (b.initialLoss e i) := by
  apply uniform_selection e.hq _ _ _ _ (h.uniform e)
  intro q
  exact indep_sub (h.independent_full e) (sup_le (h.sub e h.secret)
    (sup_le (h.prior e) (h.sub e ((b.limited i _).trans h.input)))) le_rfl

lemma select_after (h : b.Blind i f) (e : Experiment D) :
    (e.law (b.event i)).C (e.old b.S) (chooseObs (f ∘ e.f) (b.after e i)) =
    avg (b.finalLoss e i) := by
  apply uniform_selection e.hq _ _ _ _ (h.uniform e)
  intro q
  exact indep_sub (h.independent_full e) (sup_le (h.sub e h.secret)
    (sup_le (h.now e) (sup_le (h.prior e) (h.sub e ((b.limited i _).trans h.input))))) le_rfl

lemma select_info (h : b.Blind i f) (e : Experiment D) :
    (e.law (b.event i)).I (e.M i) (e.old (vec (b.Y i))) (e.old (chooseObs f (b.hidden i))) =
      avg (b.info e i) := by
  change (e.law _).I _ _ (chooseObs (f ∘ e.f) (fun q => e.old (b.hidden i q))) = _
  apply uniform_I e.hq _ _ _ _ _ (h.uniform e)
  intro q
  have hh : vec (b.Y i) ≤ D.input i := by rw [b.input_eq]; exact le_sup_left
  exact indep_sub (h.independent_full e) (sup_le (h.now e)
    (sup_le (h.sub e (hh.trans h.input)) (h.sub e ((b.limited i _).trans h.input)))) le_rfl

end Blind

namespace Compare
variable {b i} {pre post : Query Ω W.Party}

lemma pre_le (c : b.Compare i pre post) (e : Experiment D) :
    avg (b.initialLoss e i) ≤ (e.law (b.event i)).C (e.old b.S) (e.request pre) := by
  rw [← c.left.select_before]
  apply Reads.anti
  intro x hx y hy he
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  rw [same_choose,before,same_sup,e.same_request] at he
  obtain ⟨hq,⟨hs,hu,hm⟩,hl⟩ := he
  rw [e.same_request,c.preUse _ h1,c.preUse _ h2]
  exact ⟨c.reveal _ h1 _ h2 ⟨hq,hs,hl⟩,hu,hm⟩

lemma post_le (c : b.Compare i pre post) (e : Experiment D) :
    (e.law (b.event i)).C (e.old b.S) (e.request post) ≤ avg (b.finalLoss e i) := by
  rw [← c.right.select_after]
  apply Reads.anti
  intro x hx y hy he
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  rw [e.same_request,c.postUse _ h1,c.postUse _ h2] at he
  obtain ⟨hs,hu,hm⟩ := he
  have hu' : (b.T i).use (e.f x) = (b.T i).use (e.f y) := by
    simpa [c.pastUse] using congrArg (fun s : Finset W.Party => s.erase i) hu
  have hr := c.recover _ h1 _ h2 hs
  rw [same_choose,same_sup] at hr
  rw [same_choose,after,same_sup,same_sup,e.same_request]
  exact ⟨hr.1,hm i (mem_insert_self ..),⟨hr.2.1,hu',fun j hj => hm j (mem_insert_of_mem hj)⟩,hr.2.2⟩

lemma increment (c : b.Compare i pre post) (e : Experiment D)
    {m : ℕ} {ε B d η : ℝ} (g : b.Good e m ε B d η i) :
    (e.law (b.event i)).C (e.old b.S) (e.request post) -
    (e.law (b.event i)).C (e.old b.S) (e.request pre) ≤
      ε*((finite D.hp (b.event i)).C b.S (b.K i)+(d/m+η)/B) := by
  linarith only [c.post_le e,c.pre_le e,g.1]

end Compare
end Secrets.Instructions
