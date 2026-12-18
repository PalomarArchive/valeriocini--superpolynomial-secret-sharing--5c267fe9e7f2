module

public import Words.Cost

@[expose] public section

noncomputable section
namespace Secrets
open Finset Shannon
open scoped Classical

variable {Ω : Type} {W : Words} {D : Dealer Ω W.Party}

def score (e : Experiment D) (S : Obs Ω) (q : Query Ω W.Party) :=
  (finite e.hq e.t).C (e.old S) (e.request q)

lemma score_split (e : Experiment D) (S : Obs Ω) (q : Query Ω W.Party)
    (f : Ω → W.A) (h : observe f ≤ q.side) :
    score e S q = ∑ a : W.A, (e.law (D.s.filter fun x => f x = a)).C (e.old S) (e.request q) := by
  unfold score
  have he : observe (f ∘ e.f) ≤ e.request q := le_sup_of_le_left (pull_mono e.f h)
  rw [split_C e.hq (f ∘ e.f) _ _ (reads_of_le _ he)]
  apply sum_congr rfl
  intro a _
  have e1 : e.onSet (D.s.filter fun x => f x = a) = e.t.filter (fun x => (f ∘ e.f) x = a) := by
    ext x; simp only [Experiment.onSet,mem_filter,Function.comp_apply]
    exact and_congr_right (fun hx => and_iff_right (e.proj.mem x hx))
  rw [Experiment.law,e1]

structure Schedule {Ω : Type} {W : Words} {D : Dealer Ω W.Party}
    (b : Instructions W D) (h d η : ℝ) where
  ord : Fin (Fintype.card W.I) ≃ W.I
  U : Ω → W.Seed
  stage : ℕ → Query Ω W.Party
  P : Obs Ω
  event : ∀ i, b.event i = D.s.filter (fun x => W.get (U x) i.1 = i.2)
  knows : ∀ n j, observe (fun x => W.get (U x) j) ≤ (stage n).side
  compare : ∀ i, (b.event i).Nonempty → b.Compare i (stage (ord.symm i.1).val) (stage ((ord.symm i.1).val + 1))
  outer : ∀ i (hi : (b.event i).Nonempty), b.Outer i (fun x => W.get (U x) i.1) (compare i hi).V P
  bound : ∀ i, (finite D.hp (b.event i)).C b.S (b.K i) ≤ b.size i*h
  ready : ∀ i, (b.event i).Nonempty → b.Ready i (b.size i*d) (b.size i*η)
  positive : D.s.Nonempty
  secret : (finite D.hp D.s).C b.S P ≤ h
  ini : ∀ x, (stage 0).use x = ∅
  lastUse : ∀ x, (stage (Fintype.card W.I)).use x = W.word (U x)
  lastSide : (stage (Fintype.card W.I)).side = observe U ⊔ P
  coin : observe U ≤ D.full
  all : P ≤ D.full
  data : b.S ≤ D.full
  fair : Fair D.p D.s U
  independent : (finite D.hp D.s).I (vec D.input ⊔ (b.S ⊔ P)) (observe U) ⊥ = 0

namespace Schedule
variable {b : Instructions W D} {m : ℕ} {h d η ε B : ℝ}
    (a : Schedule b h d η) (e : Experiment D)

def active (b : Instructions W D) := univ.filter fun i => (b.event i).Nonempty
def Built (b : Instructions W D) (e : Experiment D) (m : ℕ) (ε B d η : ℝ) :=
  (∀ i ∈ active b, b.Good e m ε B (b.size i*d) (b.size i*η) i) ∧
  ∀ i ∉ active b, e.M i = ⊥

include a
lemma weights (j : W.I) : ∑ l : W.A, b.size (j,l) = 1 := by
  simp only [Instructions.size, a.event, ← sum_div]
  rw [sum_fiberwise D.s (fun x => W.get (a.U x) j) D.p]
  obtain ⟨x,hx⟩ := a.positive
  exact div_self (total_pos D.hp hx).ne'

lemma delta (build : Built b e m ε B d η) (he : 0 ≤ ε) (n : ℕ) (hn : n < Fintype.card W.I) :
    score e b.S (a.stage (n+1)) - score e b.S (a.stage n) ≤ ε*(h+(d/m+η)/B) := by
  let j := a.ord ⟨n,hn⟩
  let f := fun x => W.get (a.U x) j
  have eq : (a.ord.symm j).val = n := by simp [j]
  rw [score_split e _ _ f (a.knows _ j),score_split e _ _ f (a.knows _ j),← sum_sub_distrib]
  calc
    _ ≤ ∑ l : W.A, b.size (j,l) * (ε*(h+(d/m+η)/B)) := by
      apply sum_le_sum
      intro l _
      have e1 : D.s.filter (fun x => f x = l) = b.event (j,l) := (a.event (j,l)).symm
      rw [e1]
      by_cases hh : (b.event (j,l)).Nonempty
      · have ho := (a.compare (j,l) hh).increment e (build.1 _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
        dsimp only at ho
        rw [eq] at ho
        apply ho.trans
        apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (a.bound (j,l)) le_rfl) he)
        exact le_of_eq (by ring)
      · have hem := not_nonempty_iff_eq_empty.mp hh
        simp [Instructions.size,hem,Experiment.law,Experiment.onSet,finite,Entropy.C,ent]
    _ = _ := by rw [← sum_mul,a.weights,one_mul]

lemma budget (build : Built b e m ε B d η) (hh : 0 ≤ h) (hη : 0 ≤ η) :
    (finite e.hq e.t).Budget e.M (e.old a.P) (m*(h+Fintype.card W.I*η)) := by
  intro i
  by_cases hn : (b.event i).Nonempty
  · have g := build.1 i (mem_filter.mpr ⟨mem_univ _,hn⟩)
    apply b.message_cost i e _ _ (a.compare i hn) (a.outer i hn) hn (a.bound i) g
    · exact join_mono (subset_univ _)
    · exact (e.local_all i).symm.le.trans ((finite e.hq e.t).C_anti _ (sup_le_sup le_rfl (pull_mono _ a.all)))
  · have hi := build.2 i (by simp [active,hn])
    rw [hi,Entropy.bot_I]
    positivity

lemma start :
    score e b.S (a.stage 0) = (finite D.hp D.s).C b.S (a.stage 0).side := by
  apply e.proj.conditional D.hp e.hq (by intros; rfl)
  intro x _ y _
  rw [e.same_request]
  simp [a.ini]

lemma finish :
    score e b.S (a.stage (Fintype.card W.I)) =
      test W (finite e.hq e.t) (e.old b.S) e.M (e.old a.P) true := by
  let F := fun q => joinOn e.M (W.word q) ⊔ e.old a.P
  have hi := e.independent (Subset.refl _) univ (vec D.input ⊔ (b.S ⊔ a.P))
    (observe a.U) (sup_le (join_le fun j _ => D.reads j) (sup_le a.data a.all))
    a.coin (fun j _ => le_sup_of_le_left (le_vec _ j)) a.independent
  rw [Experiment.law,e.on_all] at hi
  have hs (q) : (finite e.hq e.t).I (e.old b.S ⊔ F q) (observe (a.U ∘ e.f)) ⊥ = 0 := by
    have hu : b.S ≤ vec D.input ⊔ (b.S ⊔ a.P) := le_sup_of_le_right le_sup_left
    have hp : a.P ≤ vec D.input ⊔ (b.S ⊔ a.P) := le_sup_of_le_right le_sup_right
    exact indep_sub hi (sup_le (le_sup_of_le_right (pull_mono _ hu))
      (sup_le_sup (join_mono (subset_univ _)) (pull_mono _ hp))) le_rfl
  apply Eq.trans _ (uniform_selection e.hq (a.U ∘ e.f) (e.old b.S) F hs (a.fair.lift e.proj))
  apply eq_on _ (by intros; rfl)
  intro x _ y _
  rw [e.same_request,a.lastSide,a.lastUse,a.lastUse,same_choose]
  simp only [same_sup,same_observe,F,Experiment.old,same_pull,Function.comp_apply,same_join]
  constructor
  · exact fun g => ⟨g.1.1,g.2.2,g.1.2⟩
  · exact fun g => ⟨⟨g.1,g.2.2⟩,congrArg W.word g.1,g.2.1⟩

end Schedule
end Secrets
