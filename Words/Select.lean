module

public import Words.Independence

@[expose] public section

noncomputable section
namespace Secrets
open Finset Real
open scoped Classical

variable {Ω ι : Type}
def chooseObs (f : Ω → ι) (A : ι → Obs Ω) : Obs Ω :=
  OrderDual.toDual {
    r := fun i j => f i = f j ∧ same (A (f i)) i j
    iseqv := {
      refl := fun i => ⟨rfl,same_self ..⟩
      symm := fun {i j} h => ⟨h.1.symm,by rw [← h.1]; exact same_symm h.2⟩
      trans := fun {i j k} h g => ⟨h.1.trans g.1,same_trans h.2 (by rw [h.1]; exact g.2)⟩ } }

lemma same_choose (f : Ω → ι) (A : ι → Obs Ω) (i j) :
    same (chooseObs f A) i j ↔ f i = f j ∧ same (A (f i)) i j := Iff.rfl

namespace Shannon
variable {p : Ω → ℝ} {s : Finset Ω}

lemma C_eq (hp : ∀ i, 0 < p i) (s : Finset Ω) (X Y : Obs Ω) :
    (finite hp s).C X Y = ∑ i ∈ s, loss p s X Y i := chain ..

lemma cell_sum_eq (s : Finset Ω) (D : Obs Ω) (f g : Ω → ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ cell s D i, f j = ∑ j ∈ cell s D i, g j) :
    ∑ j ∈ s, f j = ∑ j ∈ s, g j :=
  le_antisymm (cell_sum s D f g fun i hi => (h i hi).le)
    (cell_sum s D g f fun i hi => (h i hi).ge)

lemma indie_filter (hp : ∀ i, 0 < p i) {A : Obs Ω} (f : Ω → ι) [DecidableEq ι]
    (h : (finite hp s).I A (observe f) ⊥ = 0) (b : ι) {x : Ω} (hx : x ∈ s) :
    ∑ j ∈ cell s A x with f j = b, p j =
      (∑ j ∈ s with f j = b, p j) / (∑ j ∈ s, p j) * mass p s A x := by
  let U := observe (fun i => f i = b)
  have he : U ≤ observe f := by
    apply Setoid.le_def.mpr
    intro i j hh
    change f i = f j at hh
    change (f i = b) = (f j = b)
    rw [hh]
  have hf := independent_factor hp (indep_sub h le_rfl he) hx
  have ht := total_pos hp hx
  by_cases hb : f x = b
  · have e (u : Finset Ω) : cell u U x = u.filter (fun j => f j = b) := by
      ext j; simp [cell,U,hb]
    rw [sup_comm, mass, cell_sup, e] at hf
    rw [hf]
    unfold mass
    rw [e,mul_comm]
  · have e (u : Finset Ω) :
        (∑ j ∈ cell u U x,p j) = (∑ j ∈ u,p j) - ∑ j ∈ u with f j = b,p j := by
      have hh : cell u U x = u.filter (fun j => ¬f j = b) := by
        ext j; simp [cell,U,hb]
      rw [hh,eq_sub_iff_add_eq,add_comm]
      exact sum_filter_add_sum_filter_not u (fun j => f j = b) p
    rw [sup_comm] at hf
    unfold mass at *
    rw [cell_sup,e,e] at hf
    field_simp at hf ⊢
    linarith

lemma independent_integral (hp : ∀ i, 0 < p i) {A : Obs Ω} (f : Ω → ι) [DecidableEq ι]
    (h : (finite hp s).I A (observe f) ⊥ = 0) (b : ι) (g : Ω → ℝ)
    (hg : ∀ i j, same A i j → g i = g j) :
    ∑ i ∈ s with f i = b, p i * g i =
      (∑ j ∈ s with f j = b, p j) / (∑ j ∈ s, p j) * ∑ i ∈ s, p i * g i := by
  rw [sum_filter,mul_sum]
  apply cell_sum_eq s A
  intro i hi
  rw [← sum_filter]
  have hj (j) (h' : j ∈ cell s A i) : g j = g i := (hg _ _ (mem_filter.mp h').2).symm
  let c := (∑ j ∈ s with f j = b, p j) / (∑ j ∈ s, p j)
  calc
    _ = ∑ j ∈ cell s A i with f j = b, p j * g i :=
      sum_congr rfl fun j h' => by rw [hj _ (mem_filter.mp h').1]
    _ = ∑ j ∈ cell s A i, c * (p j * g i) := by
      rw [← sum_mul,indie_filter hp f h b hi,← mul_sum,← sum_mul,mul_assoc]
      rfl
    _ = _ := sum_congr rfl fun j h' => by rw [hj _ h']

lemma select_loss (hp : ∀ i, 0 < p i) (f : Ω → ι) (X : Obs Ω) (A : ι → Obs Ω)
    (h : ∀ b, (finite hp s).I (X ⊔ A b) (observe f) ⊥ = 0)
    {i} (hi : i ∈ s) :
    loss p s X (chooseObs f A) i = loss p s X (A (f i)) i := by
  have he : cell s (chooseObs f A) i = cell s (A (f i) ⊔ observe f) i := by
    ext j; simp [cell,same_choose,and_comm]
  apply Eq.trans _ (loss_of_independent hp (h (f i)) hi)
  simp only [loss,mass,cell_sup,he]

lemma select_entropy (hp : ∀ i, 0 < p i) [Fintype ι] [DecidableEq ι]
    (f : Ω → ι) (X : Obs Ω) (A : ι → Obs Ω)
    (h : ∀ b, (finite hp s).I (X ⊔ A b) (observe f) ⊥ = 0) :
    (finite hp s).C X (chooseObs f A) =
      ∑ b, ((∑ j ∈ s with f j = b, p j) / (∑ j ∈ s, p j)) * (finite hp s).C X (A b) := by
  rw [C_eq,← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro b _
  rw [C_eq]
  let g := fun j => log (mass p s (A b) j) - log (mass p s (X ⊔ A b) j)
  have hg (i j) (he : same (X ⊔ A b) i j) : g i = g j := by
    unfold g mass
    rw [cell_eq s he,cell_eq s ((same_sup ..).mp he).2]
  apply Eq.trans _ (independent_integral hp f (h b) b g hg)
  apply sum_congr rfl
  intro i hi
  rw [select_loss hp f X A h (mem_filter.mp hi).1,(mem_filter.mp hi).2]
  rfl

theorem uniform_selection (hp : ∀ i, 0 < p i) [Fintype ι] [DecidableEq ι]
    (f : Ω → ι) (X : Obs Ω) (A : ι → Obs Ω)
    (h : ∀ b, (finite hp s).I (X ⊔ A b) (observe f) ⊥ = 0)
    (uniform : ∀ b, (∑ j ∈ s with f j = b, p j) / (∑ j ∈ s, p j) =
      1 / Fintype.card ι) :
    (finite hp s).C X (chooseObs f A) = avg (fun b => (finite hp s).C X (A b)) := by
  rw [select_entropy hp f X A h]
  simp only [uniform,← mul_sum,avg]
  ring

end Shannon
end Secrets
