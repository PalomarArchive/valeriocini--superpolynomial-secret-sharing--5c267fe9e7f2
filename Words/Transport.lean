module

public import Words.Shannon
public import Words.Sampling
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {Ω Ξ : Type}

def pull (f : Ξ → Ω) (A : Obs Ω) : Obs Ξ :=
  OrderDual.toDual (Setoid.comap f (OrderDual.ofDual A))

@[simp] lemma same_pull (f : Ξ → Ω) (A : Obs Ω) (i j) :
    same (pull f A) i j ↔ same A (f i) (f j) := Iff.rfl
lemma pull_sup (f : Ξ → Ω) (A B : Obs Ω) :
    pull f (A ⊔ B) = pull f A ⊔ pull f B := rfl
@[simp] lemma pull_bot (f : Ξ → Ω) : pull f ⊥ = ⊥ := rfl
lemma pull_join {ι : Type} (f : Ξ → Ω) (X : ι → Obs Ω) (u : Finset ι) :
    pull f (joinOn X u) = joinOn (fun i => pull f (X i)) u := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih => rw [join_insert,join_insert,pull_sup,ih]
lemma same_join {ι : Type} (X : ι → Obs Ω) (u : Finset ι) (i j : Ω) :
    same (joinOn X u) i j ↔ ∀ a ∈ u, same (X a) i j := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih => simp [ih]
@[simp] lemma same_vec {ι : Type} [Fintype ι] (X : ι → Obs Ω) (i j : Ω) :
    same (vec X) i j ↔ ∀ a, same (X a) i j := by simp [vec,same_join]

namespace Shannon
variable {s : Finset Ω} {t : Finset Ξ} {p : Ω → ℝ} {q : Ξ → ℝ} {f : Ξ → Ω}

/-- A projection preserves unnormalised mass. -/
structure Maps (q : Ξ → ℝ) (t : Finset Ξ) (p : Ω → ℝ) (s : Finset Ω) (f : Ξ → Ω) :
    Prop where
  mem : ∀ i ∈ t, f i ∈ s
  fiber : ∀ j ∈ s, ∑ i ∈ t with f i = j, q i = p j

namespace Maps
variable (h : Maps q t p s f)
include h

theorem integral (g : Ω → ℝ) :
    ∑ i ∈ t, q i * g (f i) = ∑ j ∈ s, p j * g j := by
  rw [← sum_fiberwise_of_maps_to h.mem]
  apply sum_congr rfl
  intro j hj
  rw [← h.fiber j hj,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem mass_eq {A : Obs Ω} {A' : Obs Ξ}
    (e : ∀ i ∈ t, ∀ j ∈ t, same A' i j ↔ same A (f i) (f j)) {i} (hi : i ∈ t) :
    mass q t A' i = mass p s A (f i) := by
  have he := h.integral (fun j => if same A (f i) j then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at he
  unfold mass cell
  rw [← he]
  exact sum_congr (filter_congr (fun j hj => e i hi j hj)) (by intros; rfl)

theorem conditional (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) {A B : Obs Ω} {A' B' : Obs Ξ}
    (a : ∀ i ∈ t, ∀ j ∈ t, same A' i j ↔ same A (f i) (f j))
    (b : ∀ i ∈ t, ∀ j ∈ t, same B' i j ↔ same B (f i) (f j)) :
    (finite hq t).C A' B' = (finite hp s).C A B := by
  have e : ∀ i ∈ t, ∀ j ∈ t, same (A' ⊔ B') i j ↔ same (A ⊔ B) (f i) (f j) :=
    fun i hi j hj => and_congr (a i hi j hj) (b i hi j hj)
  change ent q t _ - ent q t _ = ent p s _ - ent p s _
  rw [chain,chain]
  apply Eq.trans _ (h.integral (fun j => Real.log (mass p s B j) - Real.log (mass p s (A ⊔ B) j)))
  apply sum_congr rfl
  intro i hi
  simp only [loss,h.mass_eq b hi,h.mass_eq e hi]

theorem projected (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (A B : Obs Ω) :
    (finite hq t).C (pull f A) (pull f B) = (finite hp s).C A B :=
  h.conditional hp hq (by intros; rfl) (by intros; rfl)

theorem projected_I (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (A B C : Obs Ω) :
    (finite hq t).I (pull f A) (pull f B) (pull f C) = (finite hp s).I A B C := by
  rw [Entropy.I,Entropy.I,← pull_sup,h.projected hp hq,h.projected hp hq]

end Maps

lemma maps_equiv (e : Ω ≃ Ω) (he : ∀ i, e i ∈ s ↔ i ∈ s)
    (hp : ∀ i ∈ s, p (e i) = p i) : Maps p s p s e where
  mem i hi := (he i).mpr hi
  fiber j hj := by
    have h : s.filter (fun i => e i = j) = {e.symm j} := by
      ext k
      simp only [mem_filter,mem_singleton,Equiv.eq_symm_apply]
      exact and_iff_right_of_imp (fun h => (he k).mp (h.symm ▸ hj))
    rw [h,sum_singleton,← hp (e.symm j) ((he _).mp (by simpa)),Equiv.apply_symm_apply]

end Shannon
end Secrets
