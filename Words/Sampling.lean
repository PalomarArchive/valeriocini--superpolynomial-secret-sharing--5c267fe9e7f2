module

public import Words.Information
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Section 3. Separate the use of the copy law from its construction.
The two additivity equations express conditional independence given (K,Y).
The remaining equalities express exchangeability, including the original draw. -/

noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {V : Type*} [SemilatticeSup V] [OrderBot V]

lemma avg_mul {ι : Type*} [Fintype ι] (a : ℝ) (f : ι → ℝ) :
    avg (fun i => a*f i) = a * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

def GapBound (W : Words) (E : Entropy V) (ε B : ℝ) : Prop :=
  ∀ (S : V) (Y : W.Party → V) (J : V) (d : ℝ), 0 ≤ d → E.Budget Y J d →
    gap W E S Y J ≤ ε * (E.C S J + d/B)

def vec {ι : Type*} [Fintype ι] (Z : ι → V) := joinOn Z univ

theorem le_vec {ι : Type*} [Fintype ι] (Z : ι → V) (i : ι) : Z i ≤ vec Z :=
  part_le (mem_univ i)

theorem vec_union {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : ι → V) (u : Finset ι) :
    joinOn Z u ⊔ joinOn Z uᶜ = vec Z := by rw [← join_union,sup_eq_union.symm,sup_compl_eq_top]; rfl

/-- Equation (4). -/
def Leakage {ι : Type*} (E : Entropy V) (Y : ι → V) (K T : V) (η : ℝ) :=
  ∀ i (L : Finset ι), i ∉ L → E.I (Y i) T (joinOn Y L ⊔ K) ≤ η

variable {ι : Type*} [Fintype ι] {m : ℕ}

def pairVec (S T : Fin m → V) := fun i => S i ⊔ T i
def message (S T : Fin m → V) (r : Fin m) :=
  joinOn (pairVec S T) (univ.erase r)

def splitView (Y : ι → V) (K T : V) (L : Finset ι) := joinOn Y L ⊔ (T ⊔ K)

structure CopyLaw (E : Entropy V) (Y : ι → V) (K : V) (S T : Fin m → V) (r : Fin m) :
    Prop where
  independentT : E.C (vec T) (vec Y ⊔ K) = ∑ i, E.C (T i) (vec Y ⊔ K)
  independentST : E.C (vec (pairVec S T)) (vec Y ⊔ K) =
    ∑ i, E.C (pairVec S T i) (vec Y ⊔ K)
  single : ∀ i, E.C (S i) K = E.C (S r) K
  visible : ∀ i L, E.C (S i) (splitView Y K (T i) L) =
    E.C (S r) (splitView Y K (T r) L)
  residual : ∀ i L, E.C (S i) (joinOn S (univ.erase i) ⊔ splitView Y K (vec T) L) =
    E.C (S r) (message S T r ⊔ splitView Y K (T r) L)
  side : ∀ i p L, E.I (Y p) (T i) (joinOn Y L ⊔ K) =
    E.I (Y p) (T r) (joinOn Y L ⊔ K)

namespace CopyLaw
variable {E : Entropy V} {Y : ι → V} {K : V} {S T : Fin m → V} {r : Fin m}
    (c : CopyLaw E Y K S T r) {η d : ℝ}

include c

theorem vector_entropy : E.C (vec S) (vec T ⊔ K) ≤ m * E.C (S r) K := by
  apply (E.C_anti _ le_sup_right).trans
  apply (E.subadditive (X := S) K univ).trans
  simp [c.single]

theorem vector_lower (L : Finset ι) :
    m * E.C (S r) (message S T r ⊔ splitView Y K (T r) L) ≤
      E.C (vec S) (splitView Y K (vec T) L) := by
  apply le_trans _ (E.han (X := S) (splitView Y K (vec T) L) univ)
  simp [c.residual]

theorem vector_upper (L : Finset ι) :
    E.C (vec S) (splitView Y K (vec T) L) ≤ m * E.C (S r) (splitView Y K (T r) L) := by
  apply (E.subadditive (X := S) _ univ).trans
  calc
    _ ≤ ∑ i, E.C (S i) (splitView Y K (T i) L) := by
      exact sum_le_sum fun i _ => E.C_anti _ (sup_le_sup le_rfl (sup_le_sup (le_vec T i) le_rfl))
    _ = _ := by simp [c.visible]

theorem vector_budget (h : E.Budget Y K d) (ht : Leakage E Y K (T r) η) :
    E.Budget Y (vec T ⊔ K) (d + m*η) := by
  intro p
  let L : Finset ι := {p}ᶜ
  have he : Y p ⊔ (joinOn Y L ⊔ K) = vec Y ⊔ K := by
    rw [← sup_assoc,← join_insert,show insert p L = univ by ext; simp [L]]; rfl
  have h1 := E.copies (X := T) (Y p) (joinOn Y L ⊔ K) univ
    (by rw [he]; exact c.independentT)
  have h2 : E.I (vec T) (Y p) (joinOn Y L ⊔ K) ≤ m*η := by
    apply h1.trans
    have hu : ∑ _i : Fin m, η = m*η := by simp
    rw [← hu]
    apply sum_le_sum
    intro i _
    rw [E.I_comm,c.side]
    exact ht p _ (by simp [L])
  apply (E.move ..).trans
  rw [sup_comm (joinOn _ _) (vec T), E.I_chain',add_comm]
  exact add_le_add (h p) ((E.I_comm ..).trans_le h2)

theorem leakage_many [DecidableEq ι] (ht : Leakage E Y K (T r) η) (i : Fin m) (u : Finset ι) :
    E.I (T i) (vec Y) (joinOn Y uᶜ ⊔ K) ≤ u.card * η := by
  have hu : vec Y = joinOn Y u ⊔ joinOn Y uᶜ := (vec_union ..).symm
  rw [hu,E.I_chain',← sup_assoc (joinOn Y uᶜ),sup_idem]
  have hz : E.I (T i) (joinOn Y uᶜ) (joinOn Y uᶜ ⊔ K) = 0 := by
    simp [Entropy.I]
  rw [hz,add_zero,E.I_comm]
  have hv := E.chain_bound (X := Y) (T i) (joinOn Y uᶜ ⊔ K) u (fun _ => η)
  simp only [sum_const,nsmul_eq_mul] at hv
  apply hv
  intro a ha v _ hav
  rw [← sup_assoc,← join_union,c.side]
  exact ht _ _ (by simp [ha,hav])

/-- Inequality (6), pointwise in the independent word. -/
theorem message_bound [DecidableEq ι] (ht : Leakage E Y K (T r) η) (u : Finset ι) :
    E.I (message S T r) (vec Y) (joinOn Y uᶜ ⊔ K) ≤ m*(E.C (S r) K + u.card*η) := by
  let J := joinOn Y uᶜ ⊔ K
  have e : vec Y ⊔ J = vec Y ⊔ K := by
    unfold J vec
    rw [← sup_assoc, sup_eq_left.mpr (join_mono (subset_univ _))]
  have hi := E.copies (X := pairVec S T) (vec Y) J univ
    (by rw [e]; exact c.independentST)
  apply (E.I_mono_left (join_mono (erase_subset r univ)) ..).trans
  apply hi.trans
  have hs : ∑ _i : Fin m, (E.C (S r) K + u.card*η) = m*(E.C (S r) K + u.card*η) := by simp
  rw [← hs]
  apply sum_le_sum
  intro i _
  unfold pairVec
  rw [E.I_chain]
  exact add_le_add ((E.I_le ..).trans ((E.C_anti _ (le_sup_of_le_right le_sup_right)).trans_eq
    (c.single i))) (c.leakage_many ht i u)
end CopyLaw

theorem conditional_sampling {W : Words} {E : Entropy V} {Y : W.Party → V} {K : V}
    {S T : Fin m → V} {r : Fin m} {η d ε B : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η)
    (he : 0 ≤ ε) (hb : 0 < B) (ih : GapBound W E ε B)
    (c : CopyLaw E Y K S T r) (h : E.Budget Y K d) (ht : Leakage E Y K (T r) η) :
    (avg fun q => E.C (S r) (message S T r ⊔ splitView Y K (T r) (W.word q)ᶜ)) ≤
      (avg fun q => E.C (S r) (splitView Y K (T r) (W.word q))) +
        ε*(E.C (S r) K + (d/m+η)/B) ∧
    (avg fun q => E.I (message S T r) (vec Y) (joinOn Y (W.word q)ᶜ ⊔ K)) ≤
      m*(E.C (S r) K + Fintype.card W.I*η) := by
  constructor
  · have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (fun e => by have := r.isLt; omega)
    rw [add_comm (avg _) _, ← sub_le_iff_le_add, ← avg_sub]
    apply le_of_mul_le_mul_left _ hm
    rw [← avg_mul]
    apply le_trans (b := gap W E (vec S) Y (vec T ⊔ K))
    · apply avg_mono
      intro q
      rw [mul_sub]
      exact sub_le_sub (c.vector_lower _) (c.vector_upper _)
    · apply (ih _ _ _ _ (by positivity) (c.vector_budget h ht)).trans
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add c.vector_entropy le_rfl) he)
      apply le_of_eq
      field_simp
  · apply le_trans _ (avg_const (ι := W.Seed) _).le
    apply avg_mono
    intro q
    simpa only [Words.word_card] using c.message_bound ht (W.word q)

end Secrets
