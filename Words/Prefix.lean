module

public import Words.Composition
public import PrefixSwap

@[expose] public section

/-! Claim 5. The information estimate for an arbitrary marked position
in a uniformly permuted block. Coin choices outside the block are fixed. -/
noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {V P α : Type} [SemilatticeSup V] [OrderBot V] [Fintype P]
    [DecidableEq α] [Fintype α]

omit [Fintype P] in
lemma join_image {ι : Type} (X : P → V) (f : ι → P) (u : Finset ι) :
    joinOn X (u.image f) = joinOn (X ∘ f) u := by simp [joinOn,Finset.sup_image]

/-- Side information C selected with knowledge of the marked position
is among the outside shares F. The last premise is the fresh coins condition. -/
lemma move_selected (E : Entropy V) (x y C F j : V) (h : C ≤ F)
    (ind : E.I x y (F ⊔ j) = 0) : E.I x y (C ⊔ j) ≤ E.I x F j := by
  apply (E.move x y C j).trans
  apply data_processing
  rw [E.I_chain',sup_eq_right.mpr (le_sup_of_le_left h)]
  simp [Entropy.I,sup_eq_right.mpr (le_sup_of_le_left h : C ≤ F ⊔ j)] at ind ⊢
  linarith

lemma prefix_estimate (E : Entropy V) (X : P → V) (J : V) (D : ℝ)
    (hD : 0 ≤ D) (budget : E.Budget X J D)
    (R t : ℕ) (d : α) (z : ℕ → α) (Z : α → P)
    (hd : ∀ j < R, z j ≠ d) (hz : ∀ j q, j < q → q < R → z j ≠ z q)
    (A F : Equiv.Perm α → Finset P)
    (C T : Equiv.Perm α → ℕ → V)
    (fixed : ∀ π q, q < R →
      (A (π * Equiv.swap d (z q)), F (π * Equiv.swap d (z q))) = (A π,F π))
    (small : ∀ π, (F π).card ≤ t) (disj : ∀ π, Disjoint (F π) (A π))
    (outside : ∀ π, Disjoint (F π) ((prefixSet z π R).image Z))
    (sel : ∀ π q, q < R → C π q ≤ joinOn X (F π))
    (ind : ∀ π q, q < R → E.I (X (Z (π d))) (T π q)
      (joinOn X (F π) ⊔ (joinOn (X ∘ Z) (prefixSet z π q) ⊔ (joinOn X (A π) ⊔ J))) = 0) :
    (∑ q ∈ range R, ∑ π : Equiv.Perm α,
      E.I (X (Z (π d))) (T π q) (C π q ⊔
        (joinOn (X ∘ Z) (prefixSet z π q) ⊔ (joinOn X (A π) ⊔ J)))) ≤
        Fintype.card (Equiv.Perm α) * ((t:ℝ)*D) := by
  let G := fun b : Finset P × Finset P => fun u : Finset α =>
    E.I (joinOn (X ∘ Z) u) (joinOn X b.2) (joinOn X b.1 ⊔ J)
  have he := sum_prefix_increment R d z hd hz (fun π => (A π,F π)) fixed G
  apply le_trans _ (le_trans he.le _)
  · apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro π _
    dsimp only [G]
    rw [join_insert,E.I_chain,add_sub_cancel_right]
    exact move_selected E _ _ _ _ _ (sel π q (mem_range.mp hq)) (ind π q (mem_range.mp hq))
  · have hh : ∑ _π : Equiv.Perm α, ((t:ℝ)*D) =
        Fintype.card (Equiv.Perm α) * ((t:ℝ)*D) := by simp
    rw [← hh]
    apply sum_le_sum
    intro π _
    dsimp only [G]
    rw [join_empty,E.bot_I,sub_zero,E.I_comm,← join_image]
    exact (E.coordinate budget _ (outside π) (disj π)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast small π) hD)

theorem normalized_prefix {R : ℕ} (hR : 0 < R)
    (f : ℕ → Equiv.Perm α → ℝ) (b : ℝ)
    (h : (∑ q ∈ range R, ∑ π, f q π) ≤ Fintype.card (Equiv.Perm α)*b) :
    avg (fun q : Fin R => avg (f q)) ≤ b / R := by
  have hc : 0 < (Fintype.card (Equiv.Perm α) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simp only [avg,Fintype.card_fin,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hc,mul_comm,← Finset.sum_range (fun q => ∑ π, f q π)]
  exact h

lemma restricted_budget {ι : Type} [Fintype ι] (E : Entropy V) (X : P → V)
    (J : V) {D : ℝ} (budget : E.Budget X J D)
    (f : ι ↪ P) (A : Finset P) (disj : ∀ i, f i ∉ A) :
    E.Budget (X ∘ f) (joinOn X A ⊔ J) D := by
  intro i
  rw [← join_map]
  apply E.single budget _ _ (disj _)
  intro h
  obtain ⟨j,hj,e⟩ := mem_map.mp h
  exact mem_compl.mp hj (mem_singleton.mpr (f.injective e))

end Secrets
