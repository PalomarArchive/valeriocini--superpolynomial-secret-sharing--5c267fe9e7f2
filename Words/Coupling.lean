module

public import Words.Block
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! Lift the one-block coupling to independent blocks. Dependence between
the two tests is allowed. Only their separate marginals are used. -/
noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

def Uniform (f : α → β) := ∀ g : β → ℝ, avg (g ∘ f) = avg g

lemma avg_pi [DecidableEq ι] (g : ι → α → ℝ) :
    avg (fun f : ι → α => ∏ i, g i (f i)) = ∏ i, avg (g i) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,Finset.prod_div_distrib,
    Finset.prod_const,card_univ,Fintype.prod_sum]

lemma probability_point [DecidableEq β] (b : β) :
    avg (fun x : β => if x = b then (1:ℝ) else 0) = 1 / Fintype.card β := by simp [avg]

lemma uniform_of_points [DecidableEq β] (f : α → β)
    (h : ∀ b : β, avg (fun a => if f a = b then (1:ℝ) else 0) = 1 / Fintype.card β) :
    Uniform f := by
  intro g
  have he (b : β) : (∑ a, if f a = b then g b else 0) / Fintype.card α =
      g b / Fintype.card β := by
    simpa only [avg,← mul_div_assoc,mul_sum,mul_ite,mul_one,mul_zero] using
      congrArg (g b * ·) (h b)
  rw [avg,avg]
  conv_rhs => rw [sum_div]; arg 2; ext b; rw [← he b]
  simp only [← sum_div]
  rw [sum_comm]
  simp

lemma uniform_pi [DecidableEq ι] {f : ι → α → β} (h : ∀ i, Uniform (f i)) :
    Uniform (fun x : ι → α => fun i => f i (x i)) := by
  apply uniform_of_points
  intro b
  let g := fun i a => if f i a = b i then (1:ℝ) else 0
  have hg (i) : avg (g i) = 1 / Fintype.card β :=
    (h i (fun x => if x = b i then 1 else 0)).trans (probability_point (b i))
  have he (x : ι → α) :
      (if (fun i => f i (x i)) = b then (1:ℝ) else 0) = ∏ i, g i (x i) := by
    split
    next hx => simp [g,show ∀ i, f i (x i) = b i from fun i => congrFun hx i]
    next hx =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact (prod_eq_zero (mem_univ i) (by simp [g,hi])).symm
  simp_rw [he,avg_pi,hg]
  simp [one_div]

namespace Block
variable {l : ℕ} [Nonempty α]
abbrev Coins (α : Type) (l : ℕ) := Perm α × Bits l × α

def masks (e : Bits l ≃ Slot α) (a b v : α) (x : Coins α l) :=
  (r e x.1 x.2.1 a, s e x.1 x.2.1 v a b)
def inverseMasks (e : Bits l ≃ Slot α) (a : α) (x : Coins α l) :=
  (flip (r e x.1 x.2.1 a), flip x.2.1)

theorem masks_uniform (e : Bits l ≃ Slot α) (a b v : α) : Uniform (masks e a b v) := by
  intro g
  rw [avg_prod,avg_prod g]
  simp only [Function.comp_apply,masks,avg_prod,avg_const]
  exact plus_uniform e v a b (fun x y => g (x,y))

theorem inverse_uniform (e : Bits l ≃ Slot α) (a : α) : Uniform (inverseMasks e a) := by
  intro g
  rw [avg_prod,avg_prod g]
  simp only [Function.comp_apply,inverseMasks,avg_prod,avg_const]
  exact minus_uniform e a (fun x y => g (x,y))
end Block

open Block

variable (W : Words) {l : ℕ} (e : Bits l ≃ Slot W.A)

abbrev ArrayCoins (W : Words) (l : ℕ) := W.I × W.I → Coins W.A l
abbrev Inputs (W : Words) := W.I → W.Seed

def plusSeed (U : W.Seed) (Q V : Inputs W) (x : ArrayCoins W l) :
    (step W l e).Seed :=
  (U,Q,fun p => masks e (W.get U p.1) (W.get (Q p.1) p.2) (W.get (V p.1) p.2) (x p))
def minusSeed (U : W.Seed) (V : Inputs W) (x : ArrayCoins W l) :
    (step W l e).Seed :=
  (U,V,fun p => inverseMasks e (W.get U p.1) (x p))

theorem plus_law [Nonempty W.A] (F : (step W l e).Seed → ℝ) (V : Inputs W) :
    avg (fun U => avg (fun Q => avg (fun x => F (plusSeed W e U Q V x)))) = avg F := by
  let g : W.Seed × Inputs W × (W.I × W.I → Bits l × Bits l) → ℝ := F
  change _ = avg g
  rw [avg_prod]
  congr 1
  funext U
  rw [avg_prod]
  congr 1
  funext Q
  exact uniform_pi (ι := W.I × W.I) (fun p =>
    masks_uniform e (W.get U p.1) (W.get (Q p.1) p.2) (W.get (V p.1) p.2))
    (fun x => g (U,Q,x))

theorem minus_law [Nonempty W.A] (F : (step W l e).Seed → ℝ) :
    avg (fun U => avg (fun V => avg (fun x => F (minusSeed W e U V x)))) = avg F := by
  let g : W.Seed × Inputs W × (W.I × W.I → Bits l × Bits l) → ℝ := F
  change _ = avg g
  rw [avg_prod]
  congr 1
  funext U
  rw [avg_prod]
  congr 1
  funext V
  exact uniform_pi (ι := W.I × W.I) (fun p => inverse_uniform e (W.get U p.1))
    (fun x => g (U,V,x))

end Secrets
