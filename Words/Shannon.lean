module

public import Words.Information
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Discrete Shannon entropy on finite restrictions of the sample space.
Masses need not add to one. The entropy is multiplied by the total mass.
This makes it monotone as the finite restriction grows. We use nats, so
the share/secret ratio is unchanged. -/

noncomputable section
namespace Secrets
open Finset Real
open scoped Classical

variable {Ω : Type}

abbrev Obs (Ω : Type) := OrderDual (Setoid Ω)
def observe {α : Type*} (f : Ω → α) : Obs Ω := OrderDual.toDual (Setoid.ker f)
def same (A : Obs Ω) (i j : Ω) : Prop := (OrderDual.ofDual A).r i j

@[simp] theorem same_observe {α : Type*} (f : Ω → α) (i j) :
    same (observe f) i j ↔ f i = f j := Iff.rfl
@[simp] theorem same_sup (A B : Obs Ω) (i j) :
    same (A ⊔ B) i j ↔ same A i j ∧ same B i j := Iff.rfl
@[simp] theorem same_bot (i j : Ω) : same ⊥ i j := trivial
@[simp] theorem same_self (A : Obs Ω) (i : Ω) : same A i i := (OrderDual.ofDual A).iseqv.refl _
theorem same_symm {A : Obs Ω} {i j} (h : same A i j) : same A j i :=
  (OrderDual.ofDual A).iseqv.symm h
theorem same_trans {A : Obs Ω} {i j k} (h : same A i j) (g : same A j k) : same A i k :=
  (OrderDual.ofDual A).iseqv.trans h g
theorem same_anti {A B : Obs Ω} (h : A ≤ B) {i j} (e : same B i j) : same A i j :=
  Setoid.le_def.mp (show OrderDual.ofDual B ≤ OrderDual.ofDual A from h) e

def cell (s : Finset Ω) (A : Obs Ω) (i : Ω) := s.filter (same A i)

theorem cell_sub (s : Finset Ω) (A : Obs Ω) (i : Ω) : cell s A i ⊆ s := filter_subset .. 
theorem mem_cell {s : Finset Ω} {i} (hi : i ∈ s) (A : Obs Ω) : i ∈ cell s A i :=
  mem_filter.mpr ⟨hi,same_self ..⟩
theorem cell_eq (s : Finset Ω) {A : Obs Ω} {i j} (h : same A i j) :
    cell s A i = cell s A j := by
  ext k
  simp only [cell,mem_filter]
  exact and_congr_right fun _ => ⟨same_trans (same_symm h),same_trans h⟩
theorem cell_mono {s t : Finset Ω} (hs : s ⊆ t) {A B : Obs Ω} (hab : A ≤ B) (i) :
    cell s B i ⊆ cell t A i :=
  fun _ h => mem_filter.mpr ⟨hs (mem_filter.mp h).1,same_anti hab (mem_filter.mp h).2⟩
theorem cell_sup (s : Finset Ω) (A B : Obs Ω) (i) :
    cell s (A ⊔ B) i = cell (cell s B i) A i := by
  ext j
  simp only [cell, mem_filter, same_sup]
  tauto

lemma cell_sum (s : Finset Ω) (D : Obs Ω) (f g : Ω → ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ cell s D i, f j ≤ ∑ j ∈ cell s D i, g j) :
    ∑ j ∈ s, f j ≤ ∑ j ∈ s, g j := by
  let c := cell s D
  have hm : ∀ i ∈ s, c i ∈ s.image c := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm f, ← sum_fiberwise_of_maps_to hm g]
  apply sum_le_sum
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have he : s.filter (fun j => c j = c i) = c i := by
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨hj,hj'⟩
      rw [← hj']
      exact mem_cell hj _
    · intro hj
      exact ⟨(mem_filter.mp hj).1,(cell_eq s (mem_filter.mp hj).2).symm⟩
  rw [he]
  exact h i hi

namespace Shannon
variable (p : Ω → ℝ) (s : Finset Ω)

def mass (A : Obs Ω) (i : Ω) := ∑ j ∈ cell s A i, p j
def loss (A B : Obs Ω) (i : Ω) :=
  p i * (log (mass p s B i) - log (mass p s (A ⊔ B) i))
def ent (A : Obs Ω) := ∑ i ∈ s, loss p s A ⊥ i

variable {p s} {t : Finset Ω} (hp : ∀ i, 0 < p i)

include hp in
lemma positive (A : Obs Ω) {i} (hi : i ∈ s) : 0 < mass p s A i :=
  sum_pos (fun j _ => hp j) ⟨_,mem_cell hi A⟩

include hp in
lemma nonneg (A B : Obs Ω) {i} (hi : i ∈ s) : 0 ≤ loss p s A B i := by
  apply mul_nonneg (hp i).le
  apply sub_nonneg.mpr
  apply Real.log_le_log (positive hp _ hi)
  exact sum_le_sum_of_subset_of_nonneg (cell_mono (Subset.refl _) le_sup_right i)
    fun j _ _ => (hp j).le

lemma chain (p : Ω → ℝ) (s : Finset Ω) (A B : Obs Ω) :
    ent p s (A ⊔ B) - ent p s B = ∑ i ∈ s, loss p s A B i := by
  simp only [ent,loss,sup_bot_eq,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

include hp in
lemma mass_comparison (h : s ⊆ t) (A : Obs Ω) :
    ∑ i ∈ s, p i / mass p s A i * mass p t A i ≤ ∑ i ∈ t, p i := by
  let c := cell t A
  have hm : ∀ i ∈ s, c i ∈ t.image c := fun _ hi => mem_image_of_mem _ (h hi)
  have hn : ∀ i ∈ t, c i ∈ t.image c := fun _ hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hn p]
  apply sum_le_sum
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have hf (v : Finset Ω) (hv : v ⊆ t) :
      v.filter (fun j => c j = c i) = cell v A i := by
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨hj,e⟩
      have hh : j ∈ c i := e ▸ (show j ∈ c j from mem_cell (hv hj) _)
      exact mem_filter.mpr ⟨hj,(mem_filter.mp hh).2⟩
    · intro hj
      exact ⟨(mem_filter.mp hj).1,(cell_eq t (mem_filter.mp hj).2).symm⟩
  rw [hf s h,hf t (Subset.refl _)]
  calc
    _ = ∑ j ∈ cell s A i, p j / mass p s A i * mass p t A i := by
      apply sum_congr rfl
      intro j hj
      have e : same A i j := (mem_filter.mp hj).2
      simp only [mass,cell_eq s e,cell_eq t e]
    _ ≤ _ := by
      rw [← sum_mul]
      simp only [div_eq_mul_inv, ← sum_mul]
      change mass p s A i * (mass p s A i)⁻¹ * mass p t A i ≤ mass p t A i
      by_cases he : mass p s A i = 0
      · simpa [he] using (positive hp A hi).le
      rw [mul_inv_cancel₀ he,one_mul]

lemma log_calc {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (log b - log a) - (log d - log c) ≤ c / a * (b / d) - 1 := by
  apply le_trans _ (Real.log_le_sub_one_of_pos (show 0 < c/a*(b/d) by positivity))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div hc.ne' ha.ne',
    Real.log_div hb.ne' hd.ne']
  exact le_of_eq (by ring)

include hp in
lemma compare (h : s ⊆ t) (A : Obs Ω) {B D : Obs Ω} (hd : B ≤ D) :
    ∑ i ∈ s, loss p s A D i ≤ ∑ i ∈ s, loss p t A B i := by
  apply cell_sum s D
  intro i hi
  let b := mass p s D i
  let d := mass p t B i
  have hb : 0 < b := positive hp _ hi
  have hd' : 0 < d := positive hp _ (h hi)
  have comp : ∑ j ∈ cell s D i, p j / mass p s (A ⊔ D) j * mass p t (A ⊔ B) j ≤ d := by
    apply le_trans _ (mass_comparison hp (cell_mono h hd i) A)
    apply le_of_eq
    refine sum_congr rfl fun j hj => ?_
    have e : same D i j := (mem_filter.mp hj).2
    simp only [mass,cell_sup,cell_eq s e,cell_eq t (same_anti hd e)]
  rw [← sub_nonpos, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ cell s D i, (p j / mass p s (A ⊔ D) j * mass p t (A ⊔ B) j * (b/d) - p j) := by
      apply sum_le_sum
      intro j hj
      have hj' := cell_sub _ _ _ hj
      have e : same D i j := (mem_filter.mp hj).2
      have e1 : mass p s D j = b := by unfold b mass; rw [cell_eq s e]
      have e2 : mass p t B j = d := by unfold d mass; rw [cell_eq t (same_anti hd e)]
      unfold loss
      rw [e1,e2,← mul_sub]
      apply le_trans (mul_le_mul_of_nonneg_left (log_calc (positive hp (A ⊔ D) hj') hb
        (positive hp (A ⊔ B) (h hj')) hd') (hp j).le)
      exact le_of_eq (by ring)
    _ ≤ 0 := by
      rw [sum_sub_distrib,← sum_mul]
      apply sub_nonpos.mpr
      exact (mul_le_mul_of_nonneg_right comp (show 0 ≤ b/d by positivity)).trans_eq
        (by rw [mul_div_cancel₀ _ hd'.ne']; rfl)

def finite (hp : ∀ i, 0 < p i) (s : Finset Ω) : Entropy (Obs Ω) where
  H := ent p s
  empty := by simp [ent,loss]
  mono := by
    intro A B h
    apply sub_nonneg.mp
    have e := chain p s B A
    rw [sup_eq_left.mpr h] at e
    rw [e]
    exact sum_nonneg fun _ hi => nonneg hp _ _ hi
  reduces := by
    intro A B D h
    rw [chain,chain]
    exact compare hp (Subset.refl s) A h

include hp in
theorem increasing {A B : Obs Ω} : Monotone (fun s => (finite hp s).C A B) := by
  intro s t h
  change ent p s (A ⊔ B) - ent p s B ≤ ent p t (A ⊔ B) - ent p t B
  rw [chain,chain]
  apply (compare hp h A (le_refl B)).trans
  exact sum_le_sum_of_subset_of_nonneg h fun _ hi _ => nonneg hp A B hi

end Shannon
end Secrets
