module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-! The finite reindexing used in Claim 5 of the manuscript.
The sums are unnormalised. No probability or entropy hypothesis is involved. -/

namespace Secrets
open Finset

variable {α β : Type*} [DecidableEq α]

/-- Fix an outer letter. The data tuple and reserve tuple have the same joint
law for each choice of the exceptional column v. Here u v is an unused slot,
and t is the slot belonging to the fixed outer letter. -/
theorem sum_replace_column [Fintype α] {ι κ G : Type*} [DecidableEq ι] [AddCommMonoid G]
    (u : ι → α) (t : α) (z : κ → α) (v : ι) (hu : Function.Injective u)
    (ht : ∀ b, u b ≠ t) (hzu : ∀ j, z j ≠ u v) (hzt : ∀ j, z j ≠ t)
    (F : (ι → α) → (κ → α) → G) :
    (∑ π : Equiv.Perm α, F (fun b => π (if b = v then t else u b)) (π ∘ z)) =
      ∑ π : Equiv.Perm α, F (π ∘ u) (π ∘ z) := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (u v) t)) _ _ ?_
  intro π
  simp only [Equiv.coe_mulRight]
  congr 1
  · funext b
    by_cases h : b = v
    · simp [h]
    · simp only [Function.comp_apply, Equiv.Perm.mul_apply, h, ↓reduceIte,
        Equiv.swap_apply_of_ne_of_ne (hu.ne h) (ht b)]
  · funext j
    simp only [Function.comp_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hzu j) (hzt j)]

/-- Images of the first q reserve positions under a permutation. -/
def prefixSet (z : ℕ → α) (π : Equiv.Perm α) (q : ℕ) : Finset α :=
  (range q).image fun j => π (z j)

theorem prefix_swap (z : ℕ → α) (d : α) (π : Equiv.Perm α) (q : ℕ)
    (hd : ∀ j < q, z j ≠ d) (hz : ∀ j < q, z j ≠ z q) :
    prefixSet z (π * Equiv.swap d (z q)) q = prefixSet z π q := by
  apply Finset.image_congr
  intro j hj
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
    (hd j (mem_range.mp hj)) (hz j (mem_range.mp hj))]

/-- With the rest of the observation fixed, the sum of the increments from
inserting the marked position at a random prefix equals the full increment.
Take F c A to be the mutual information of the shares at A with the outside
shares, given the information described by c. -/
theorem sum_prefix_increment [Fintype α] (R : ℕ) (d : α) (z : ℕ → α)
    (hd : ∀ j < R, z j ≠ d) (hz : ∀ j q, j < q → q < R → z j ≠ z q)
    (c : Equiv.Perm α → β)
    (hc : ∀ π q, q < R → c (π * Equiv.swap d (z q)) = c π)
    {G : Type*} [AddCommGroup G] (F : β → Finset α → G) :
    (∑ q ∈ range R, ∑ π : Equiv.Perm α,
      (F (c π) (insert (π d) (prefixSet z π q)) - F (c π) (prefixSet z π q))) =
      ∑ π : Equiv.Perm α, (F (c π) (prefixSet z π R) - F (c π) ∅) := by
  calc
    _ = ∑ q ∈ range R, ∑ π : Equiv.Perm α,
        (F (c π) (prefixSet z π (q + 1)) - F (c π) (prefixSet z π q)) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      have h := mem_range.mp hq
      refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap d (z q))) _ _ ?_
      intro π
      have hs := prefix_swap z d π q (fun j hj => hd j (hj.trans h))
        (fun j hj => hz j q hj h)
      have hstep (σ : Equiv.Perm α) :
          prefixSet z σ (q + 1) = insert (σ (z q)) (prefixSet z σ q) := by
        simp only [prefixSet, range_add_one, image_insert]
      simp only [Equiv.coe_mulRight, hstep, hc π q h, hs,
        Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro π _
      simpa only [prefixSet, range_zero, image_empty] using
        (Finset.sum_range_sub (fun k => F (c π) (prefixSet z π k)) R)

#print axioms sum_replace_column
#print axioms sum_prefix_increment
end Secrets
