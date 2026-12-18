module

public import Words.Experiment

@[expose] public section

/-! Equality in the entropy comparison. This is used to remove independent
coins even when the observation to be made is chosen by those coins. -/
noncomputable section
namespace Secrets.Shannon
open Finset Real
open scoped Classical
variable {Ω : Type} {p : Ω → ℝ} {s : Finset Ω}

lemma mass_bot (p : Ω → ℝ) (s : Finset Ω) (i : Ω) : mass p s ⊥ i = ∑ j ∈ s, p j := by
  simp [mass,cell]

lemma total_pos (hp : ∀ i, 0 < p i) {i : Ω} (hi : i ∈ s) : 0 < ∑ j ∈ s, p j := by
  simpa only [mass_bot] using positive hp ⊥ hi

def likelihood (p : Ω → ℝ) (s : Finset Ω) (X Y : Obs Ω) (i : Ω) :=
  mass p s X i / mass p s (X ⊔ Y) i * (mass p s Y i / (∑ j ∈ s, p j))

lemma likelihood_pos (hp : ∀ i, 0 < p i) (X Y : Obs Ω) {i : Ω} (hi : i ∈ s) :
    0 < likelihood p s X Y i := mul_pos
  (div_pos (positive hp _ hi) (positive hp _ hi))
  (div_pos (positive hp _ hi) (total_pos hp hi))

lemma likelihood_bound (hp : ∀ i, 0 < p i) (s : Finset Ω) (X Y : Obs Ω) :
    ∑ i ∈ s, p i * likelihood p s X Y i ≤ ∑ i ∈ s, p i := by
  apply cell_sum s Y
  intro i hi
  let d := ∑ j ∈ s, p j
  let b := mass p s Y i
  have hd : 0 < d := total_pos hp hi
  have hb : 0 < b := positive hp Y hi
  have comp : ∑ j ∈ cell s Y i, p j / mass p s (X ⊔ Y) j * mass p s X j ≤ d := by
    apply le_trans _ (mass_comparison hp (cell_sub s Y i) X)
    apply le_of_eq
    refine sum_congr rfl fun j hj => ?_
    have e : same Y i j := (mem_filter.mp hj).2
    simp only [mass,cell_sup,cell_eq s e]
  apply le_trans _ ((mul_le_mul_of_nonneg_right comp (show 0 ≤ b/d by positivity)).trans_eq
    (show d * (b/d) = ∑ j ∈ cell s Y i, p j from mul_div_cancel₀ _ hd.ne'))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  have e : mass p s Y j = b := by unfold b mass; rw [cell_eq s (mem_filter.mp hj).2]
  unfold likelihood
  rw [e]
  unfold d
  exact le_of_eq (by ring)

lemma likelihood_log (hp : ∀ i, 0 < p i) (s : Finset Ω) (X Y : Obs Ω) :
    ∑ i ∈ s, p i * log (likelihood p s X Y i) = -(finite hp s).I X Y ⊥ := by
  have hx (A B : Obs Ω) : (finite hp s).C A B = ∑ i ∈ s, loss p s A B i := chain ..
  rw [Entropy.I,sup_bot_eq,hx,hx,← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have hxpos := positive hp X hi
  have hy := positive hp Y hi
  have hxy := positive hp (X ⊔ Y) hi
  have ht := total_pos hp hi
  simp only [loss,likelihood,mass_bot,sup_bot_eq]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div hxpos.ne' hxy.ne',
      Real.log_div hy.ne' ht.ne']
  ring

lemma independent_factor (hp : ∀ i, 0 < p i) {X Y : Obs Ω}
    (h : (finite hp s).I X Y ⊥ = 0) {i : Ω} (hi : i ∈ s) :
    mass p s (X ⊔ Y) i = mass p s X i * (mass p s Y i / (∑ j ∈ s, p j)) := by
  have he : likelihood p s X Y i = 1 := by
    by_contra hn
    have hu : ∑ j ∈ s, p j * log (likelihood p s X Y j) <
        ∑ j ∈ s, (p j * likelihood p s X Y j - p j) := by
      apply sum_lt_sum
      · intro j hj
        simpa [mul_sub] using mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (likelihood_pos hp X Y hj)) (hp j).le
      · refine ⟨i,hi,?_⟩
        simpa [mul_sub] using mul_lt_mul_of_pos_left
          (Real.log_lt_sub_one_of_pos (likelihood_pos hp X Y hi) hn) (hp i)
    rw [likelihood_log hp,h,neg_zero,sum_sub_distrib] at hu
    exact (not_lt_of_ge (sub_nonpos.mpr (likelihood_bound hp s X Y))) hu
  unfold likelihood at he
  rw [div_mul_eq_mul_div,div_eq_iff (positive hp (X ⊔ Y) hi).ne',one_mul] at he
  exact he.symm

lemma independence_of_factor (hp : ∀ i, 0 < p i) {X Y : Obs Ω}
    (h : ∀ i ∈ s, mass p s (X ⊔ Y) i =
      mass p s X i * (mass p s Y i / (∑ j ∈ s, p j))) : (finite hp s).I X Y ⊥ = 0 := by
  apply neg_eq_zero.mp
  rw [← likelihood_log]
  apply sum_eq_zero
  intro i hi
  have he : likelihood p s X Y i = 1 := by
    unfold likelihood
    rw [div_mul_eq_mul_div,← h i hi,div_self (positive hp _ hi).ne']
  simp [he]

lemma indep_sub {V : Type} [SemilatticeSup V] [OrderBot V] {E : Entropy V}
    {X Y A B : V} (h : E.I X Y ⊥ = 0) (ha : A ≤ X) (hb : B ≤ Y) : E.I A B ⊥ = 0 :=
  le_antisymm ((E.I_mono_left ha _ _).trans ((E.I_mono _ hb _).trans_eq h)) (E.I_nonneg ..)

lemma loss_of_independent (hp : ∀ i, 0 < p i) {X Y A : Obs Ω}
    (h : (finite hp s).I (X ⊔ Y) A ⊥ = 0) {i : Ω} (hi : i ∈ s) :
    loss p s X (Y ⊔ A) i = loss p s X Y i := by
  have hs := indep_sub h le_sup_right le_rfl
  rw [loss,loss,← sup_assoc,independent_factor hp h hi,independent_factor hp hs hi,
    Real.log_mul (positive hp _ hi).ne' (div_pos (positive hp _ hi) (total_pos hp hi)).ne',
    Real.log_mul (positive hp _ hi).ne' (div_pos (positive hp _ hi) (total_pos hp hi)).ne']
  ring

end Secrets.Shannon
