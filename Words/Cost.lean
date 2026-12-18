module

public import Words.Views

@[expose] public section

/-! Switch from the selected-letter event to the full distribution
for the message cost. No conditioning on the outer seed in the final bound. -/

noncomputable section
namespace Secrets
open Finset Shannon
open scoped Classical
variable {Ω ι : Type} [Fintype ι] {D : Dealer Ω ι}

lemma Experiment.factor_I {β : Type} [DecidableEq β] (e : Experiment D) (A : Obs Ω)
    (f : Ω → β) (b : β) (X Y Z : Obs e.State)
    (h : (finite D.hp D.s).I A (observe f) ⊥ = 0)
    (ha : A ≤ D.full) (hf : observe f ≤ D.full) (hin : ∀ i, D.input i ≤ A)
    (le : X ⊔ (Y ⊔ Z) ≤ vec e.M ⊔ e.old A) :
    (e.law (D.s.filter fun x => f x = b)).I X Y Z =
      ((∑ x ∈ D.s with f x = b, D.p x) / ∑ x ∈ D.s,D.p x) * (finite e.hq e.t).I X Y Z := by
  have hh := e.independent (Subset.refl _) univ A (observe f) ha hf (fun i _ => hin i) h
  rw [Experiment.law,e.on_all] at hh
  have eq : e.onSet (D.s.filter fun x => f x = b) = e.t.filter (fun x => (f ∘ e.f) x = b) := by
    ext x
    simp only [Experiment.onSet,mem_filter,Function.comp_apply]
    exact and_congr_right (fun hx => and_iff_right (e.proj.mem x hx))
  rw [Experiment.law,eq,scale_I e.hq (f ∘ e.f) b X Y Z (indep_sub hh le le_rfl)]
  simp only [Function.comp_apply,e.proj.reweight,e.proj.total]

namespace Instructions
variable {W : Words} {D : Dealer Ω W.Party}
variable (b : Instructions W D) (i : W.Party)

def size : ℝ := (∑ x ∈ b.event i, D.p x) / (∑ x ∈ D.s, D.p x)

lemma size_pos (hne : (b.event i).Nonempty) : 0 < b.size i := by
  obtain ⟨x,hx⟩ := hne
  exact div_pos (total_pos D.hp hx) (total_pos D.hp (b.valid i hx))

structure Outer (f : Ω → W.A) (V : Ω → W.Seed) (P : Obs Ω) : Prop where
  event : b.event i = D.s.filter (fun x => f x = i.2)
  independent : (finite D.hp D.s).I (vec D.input ⊔ P) (observe f) ⊥ = 0
  coin : observe f ≤ D.full
  all : P ≤ D.full
  contains : chooseObs V (b.hidden i) ≤ P

theorem message_cost (e : Experiment D) (pre post : Query Ω W.Party)
    (c : b.Compare i pre post) {f : Ω → W.A} {P : Obs Ω} (outer : b.Outer i f c.V P)
    (hne : (b.event i).Nonempty)
    {m : ℕ} {ε B d η h : ℝ}
    (hs : (finite D.hp (b.event i)).C b.S (b.K i) ≤ b.size i*h)
    (g : b.Good e m ε B (b.size i*d) (b.size i*η) i) :
    ∀ Z : Obs e.State, Z ≤ vec e.M →
      (finite e.hq e.t).C (e.M i) (Z ⊔ e.old P) ≥
        (finite e.hq e.t).C (e.M i) (e.old (D.input i)) →
      (finite e.hq e.t).I (e.M i) Z (e.old P) ≤ m*(h + (Fintype.card W.I : ℝ)*η) := by
  intro Z _ he
  let A := chooseObs c.V (b.hidden i)
  let Y := vec (b.Y i)
  let E := finite e.hq e.t
  have ha : A ≤ P := outer.contains
  have hK : b.K i ≤ A := by
    apply le_obs
    intro x y he'
    exact ((same_sup ..).mp ((same_choose ..).mp he').2).2
  have hY : Y ≤ D.input i := by rw [b.input_eq]; exact le_sup_left
  have hcost : E.I (e.M i) Z (e.old P) ≤ E.I (e.M i) (e.old Y) (e.old A) := by
    rw [Entropy.I,Entropy.I]
    apply sub_le_sub (E.C_anti _ (pull_mono _ ha))
    have hu : D.input i ≤ Y ⊔ A := by rw [b.input_eq]; exact sup_le_sup le_rfl hK
    exact (E.C_anti _ (pull_mono e.f hu)).trans he
  have eq : (e.law (b.event i)).I (e.M i) (e.old Y) (e.old A) =
      b.size i * E.I (e.M i) (e.old Y) (e.old A) := by
    rw [size,outer.event]
    apply e.factor_I (vec D.input ⊔ P) f i.2 _ _ _ outer.independent
      (sup_le (join_le fun j _ => D.reads j) outer.all) outer.coin
      (fun j => le_sup_of_le_left (le_vec _ j))
    exact sup_le_sup (le_vec _ i)
      (pull_mono _ (sup_le_sup (hY.trans (le_vec _ i)) ha))
  apply hcost.trans
  apply le_of_mul_le_mul_left _ (b.size_pos i hne)
  rw [← eq]
  apply le_trans (c.right.select_info e).le
  apply g.2.trans
  have hmul := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ m by positivity)
  linarith

end Instructions
end Secrets
