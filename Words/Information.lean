module

public import Words.Construction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Entropy calculus for finite joins of observations. The order means
"can be recovered from". No independence is inferred from disjointness. -/

noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {V : Type*} [SemilatticeSup V] [OrderBot V]

structure Entropy (V : Type*) [SemilatticeSup V] [OrderBot V] where
  H : V → ℝ
  empty : H ⊥ = 0
  mono : Monotone H
  reduces : ∀ x {u v}, u ≤ v → H (x ⊔ v) - H v ≤ H (x ⊔ u) - H u

def joinOn {ι : Type*} (X : ι → V) (s : Finset ι) := s.sup X

variable {ι : Type*} {X : ι → V} {s t : Finset ι}

@[simp] theorem join_empty (Y : ι → V) : joinOn Y ∅ = ⊥ := by simp [joinOn]
@[simp] theorem join_insert [DecidableEq ι] (Y : ι → V) (i : ι) (u : Finset ι) :
    joinOn Y (insert i u) = Y i ⊔ joinOn Y u := by simp [joinOn]
@[simp] theorem join_union [DecidableEq ι] (Y : ι → V) (u v : Finset ι) :
    joinOn Y (u ∪ v) = joinOn Y u ⊔ joinOn Y v := Finset.sup_union
theorem join_mono (h : s ⊆ t) : joinOn X s ≤ joinOn X t := Finset.sup_mono h
theorem part_le {i : ι} (h : i ∈ s) : X i ≤ joinOn X s := Finset.le_sup h
theorem join_le {v : V} (h : ∀ i ∈ s, X i ≤ v) : joinOn X s ≤ v := Finset.sup_le h

namespace Entropy
variable (E : Entropy V)
def C (x j : V) := E.H (x ⊔ j) - E.H j
def I (x y j : V) := E.C x j - E.C x (y ⊔ j)

@[simp] theorem C_bot (x : V) : E.C x ⊥ = E.H x := by simp [C,E.empty]
@[simp] theorem bot_C (j : V) : E.C ⊥ j = 0 := by simp [C]
@[simp] theorem bot_I (y j : V) : E.I ⊥ y j = 0 := by simp [I]
@[simp] theorem I_bot (x j : V) : E.I x ⊥ j = 0 := by simp [I]
theorem C_nonneg (x j : V) : 0 ≤ E.C x j := sub_nonneg.mpr (E.mono le_sup_right)
theorem C_anti (x : V) {j k : V} (h : j ≤ k) : E.C x k ≤ E.C x j := E.reduces x h
theorem C_mono {x y : V} (h : x ≤ y) (j : V) : E.C x j ≤ E.C y j :=
  sub_le_sub_right (E.mono (sup_le_sup h (le_refl j))) _
theorem C_le (x j : V) : E.C x j ≤ E.H x := (E.C_anti x bot_le).trans_eq (E.C_bot x)
theorem C_chain (x y j : V) : E.C (x ⊔ y) j = E.C x (y ⊔ j) + E.C y j := by
  simp only [C,sup_assoc]; ring
theorem I_nonneg (x y j : V) : 0 ≤ E.I x y j :=
  sub_nonneg.mpr (E.C_anti _ le_sup_right)
theorem I_comm (x y j : V) : E.I x y j = E.I y x j := by
  simp only [I,C,← sup_assoc,sup_comm x y]; ring
theorem I_le (x y j : V) : E.I x y j ≤ E.C x j :=
  sub_le_self _ (E.C_nonneg ..)
theorem I_chain (x y z j : V) :
    E.I (x ⊔ y) z j = E.I x z (y ⊔ j) + E.I y z j := by
  simp only [I,C_chain,sup_left_comm y z]; ring
theorem I_chain' (x y z j : V) :
    E.I x (y ⊔ z) j = E.I x y (z ⊔ j) + E.I x z j := by
  simp only [I,sup_assoc]; ring
theorem I_mono (x : V) {y z : V} (h : y ≤ z) (j : V) : E.I x y j ≤ E.I x z j := by
  unfold I
  exact sub_le_sub_left (E.C_anti _ (sup_le_sup h (le_refl j))) _
theorem I_mono_left {x y : V} (h : x ≤ y) (z j : V) : E.I x z j ≤ E.I y z j := by
  rw [I_comm, I_comm _ y]; exact E.I_mono _ h _
theorem move (x y z j : V) : E.I x y (z ⊔ j) ≤ E.I x (y ⊔ z) j := by
  rw [I_chain']; exact le_add_of_nonneg_right (E.I_nonneg ..)
theorem move_left (x y z j : V) : E.I x y (z ⊔ j) ≤ E.I (x ⊔ z) y j := by
  rw [I_chain]; exact le_add_of_nonneg_right (E.I_nonneg ..)

/-- The bound d is common to the coordinates and follows conditioning on j. -/
def Budget [Fintype ι] (Y : ι → V) (j : V) (d : ℝ) : Prop :=
  ∀ i, E.I (Y i) (joinOn Y {i}ᶜ) j ≤ d

theorem budget_entropy [Fintype ι] (j : V) {d : ℝ} (h : ∀ i, E.H (X i) ≤ d) :
    E.Budget X j d := fun i => (E.I_le ..).trans ((E.C_le ..).trans (h i))

theorem single [Fintype ι] {j : V} {d : ℝ} (h : E.Budget X j d) (i : ι)
    (hi : i ∉ s) (hi' : i ∉ t) : E.I (X i) (joinOn X s) (joinOn X t ⊔ j) ≤ d := by
  apply (E.move ..).trans
  apply le_trans _ (h i)
  apply E.I_mono
  rw [← join_union]
  apply join_mono
  intro b hb
  simp only [mem_compl,mem_singleton]
  rintro rfl
  exact (mem_union.mp hb).elim hi hi'

/-- Equation (3). No disjointness between the second and third sets is needed. -/
theorem coordinate [Fintype ι] {j : V} {d : ℝ} (h : E.Budget X j d) (u : Finset ι)
    (hs : Disjoint u s) (ht : Disjoint u t) :
    E.I (joinOn X u) (joinOn X s) (joinOn X t ⊔ j) ≤ u.card * d := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [disjoint_insert_left] at hs ht
    rw [join_insert, I_chain, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm (_ * d)]
    rw [← sup_assoc, ← join_union]
    exact add_le_add (E.single h _ hs.1 (fun h' => (mem_union.mp h').elim ha ht.1))
      (ih hs.2 ht.2)

/-- Chain rule with an arbitrary subset of previously revealed shares. -/
theorem chain_bound (x j : V) (u : Finset ι) (b : ι → ℝ)
    (h : ∀ i ∈ u, ∀ v ⊆ u, i ∉ v → E.I (X i) x (joinOn X v ⊔ j) ≤ b i) :
    E.I (joinOn X u) x j ≤ ∑ i ∈ u, b i := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [join_insert,I_chain,sum_insert ha]
    exact add_le_add (h a (mem_insert_self ..) u (subset_insert ..) ha)
      (ih fun i hi v hv => h i (mem_insert_of_mem hi) v (hv.trans (subset_insert ..)))

theorem subadditive (j : V) (u : Finset ι) :
    E.C (joinOn X u) j ≤ ∑ i ∈ u, E.C (X i) j := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [join_insert,C_chain,sum_insert ha]
    exact add_le_add (E.C_anti _ le_sup_right) ih

theorem han [DecidableEq ι] (j : V) (u : Finset ι) :
    ∑ i ∈ u, E.C (X i) (joinOn X (u.erase i) ⊔ j) ≤ E.C (joinOn X u) j := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [join_insert,C_chain,sum_insert ha,erase_insert ha]
    refine add_le_add le_rfl (le_trans (sum_le_sum ?_) ih)
    intro i _
    exact E.C_anti _ (sup_le_sup_right (join_mono (erase_subset_erase _ (subset_insert ..))) _)

/-- Equation (7) in entropy form. -/
theorem copies (x j : V) (u : Finset ι)
    (h : E.C (joinOn X u) (x ⊔ j) = ∑ i ∈ u, E.C (X i) (x ⊔ j)) :
    E.I (joinOn X u) x j ≤ ∑ i ∈ u, E.I (X i) x j := by
  simp only [I,h,sum_sub_distrib]
  exact sub_le_sub_right (E.subadditive ..) _

end Entropy

def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

@[simp] lemma avg_const {ι : Type*} [Fintype ι] [Nonempty ι] (a : ℝ) :
    avg (fun _ : ι => a) = a := by
  have p := Fintype.card_pos (α := ι)
  simp only [avg, sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma avg_mono [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_sub [Fintype ι] (f g : ι → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

def gap (W : Words) (E : Entropy V) (S : V) (Y : W.Party → V) (J : V) :=
  avg fun q => E.C S (joinOn Y (W.word q)ᶜ ⊔ J) - E.C S (joinOn Y (W.word q) ⊔ J)

end Secrets
