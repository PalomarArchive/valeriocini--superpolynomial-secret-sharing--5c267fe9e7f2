module

public import Words.Transport
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Conditional product of any positive finite number of copies.
Every sample is a tuple of original atoms in a single R-cell. -/

noncomputable section
namespace Secrets.Conditional
open Finset Fintype Shannon Real
open scoped Classical

variable {Ω : Type} {m : ℕ}

def support (s : Finset Ω) (R : Obs Ω) (m : ℕ) : Finset (Fin m → Ω) :=
  (piFinset fun _ => s).filter fun f => ∀ i j, same R (f i) (f j)

def weight (p : Ω → ℝ) (s : Finset Ω) (R : Obs Ω) (r : Fin m) (f : Fin m → Ω) : ℝ :=
  if f r ∈ s then mass p s R (f r) * ∏ j, (p (f j) / mass p s R (f r)) else 1

def atIdx (i : Fin m) (X : Obs Ω) := pull (fun f : Fin m → Ω => f i) X
def copiesOf (m : ℕ) (X : Obs Ω) := fun i : Fin m => atIdx i X

variable {p : Ω → ℝ} {s : Finset Ω} {R : Obs Ω} {r : Fin m} {f : Fin m → Ω}

theorem mem : f ∈ support s R m ↔ (∀ i, f i ∈ s) ∧ (∀ i j, same R (f i) (f j)) := by
  simp only [support,mem_filter,mem_piFinset]

theorem pos (hp : ∀ i, 0 < p i) (s : Finset Ω) (R : Obs Ω) (r : Fin m) :
    ∀ f, 0 < weight p s R r f := by
  intro f
  unfold weight
  split
  next h =>
    have h' := positive hp R h
    exact mul_pos h' (prod_pos fun i _ => div_pos (hp _) h')
  next => exact one_pos

lemma restrict_product (p : Ω → ℝ) (s : Finset Ω) (R : Obs Ω) (r : Fin m) (x : Ω)
    (u : Fin m → Finset Ω) (h : ∀ i, u i ⊆ cell s R x) :
    ∑ f ∈ piFinset u, weight p s R r f =
    mass p s R x * ∏ i, ((∑ y ∈ u i, p y) / mass p s R x) := by
  simp only [sum_div]
  rw [prod_univ_sum u (fun _ y => p y / mass p s R x),mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨hr,he⟩ := mem_filter.mp (h r (mem_piFinset.mp hf r))
  simp only [weight,hr,↓reduceIte,mass,cell_eq s he]

lemma marginal (hp : ∀ i, 0 < p i) (s : Finset Ω) (R : Obs Ω) (r i : Fin m) :
    Maps (weight p s R r) (support s R m) p s (fun f => f i) where
  mem _ hf := (mem.mp hf).1 _
  fiber x hx := by
    let u : Fin m → Finset Ω := fun j => if j = i then {x} else cell s R x
    have hu : ∀ j, u j ⊆ cell s R x := by
      intro j
      simp only [u]
      split
      · exact singleton_subset_iff.mpr (mem_cell hx R)
      · exact Subset.refl _
    have he : (support s R m).filter (fun f => f i = x) = piFinset u := by
      ext f
      simp only [mem_filter,mem,mem_piFinset]
      constructor
      · rintro ⟨⟨hs,ha⟩,rfl⟩ j
        by_cases hj : j = i
        · simp [u,hj]
        · simp only [u,hj,↓reduceIte]
          exact mem_filter.mpr ⟨hs j,ha i j⟩
      · intro hf
        have h j := mem_filter.mp (hu j (hf j))
        exact ⟨⟨fun j => (h j).1,fun j k => same_trans (same_symm (h j).2) (h k).2⟩,
          by simpa [u] using hf i⟩
    rw [he,restrict_product p s R r x u hu]
    have hm := positive hp R hx
    rw [Finset.prod_eq_single i]
    · simp [u,mul_div_cancel₀ _ hm.ne']
    · intro j _ hj
      simp only [u,hj,↓reduceIte]
      exact div_self hm.ne'
    · simp

lemma cell_formula (s : Finset Ω) (R A : Obs Ω) (r : Fin m) (hf : f ∈ support s R m) :
    cell (support s R m) (vec (copiesOf m A) ⊔ atIdx r R) f =
      piFinset (fun i => cell s (A ⊔ R) (f i)) := by
  ext g
  rw [cell, mem_filter]
  simp only [cell,mem_filter,mem,same_sup,same_vec,copiesOf,atIdx,same_pull,mem_piFinset]
  have h := (mem.mp hf).2
  constructor
  · rintro ⟨⟨hs,he⟩,ha,hr⟩ i
    exact ⟨hs i,ha i,same_trans (h i r) (same_trans hr (he r i))⟩
  · intro hg
    exact ⟨⟨fun i => (hg i).1,fun i j => same_trans (same_symm (hg i).2.2)
      (same_trans (h i j) (hg j).2.2)⟩,fun i => (hg i).2.1,(hg r).2.2⟩

lemma product_formula (p : Ω → ℝ) (r : Fin m) (hf : f ∈ support s R m) (A : Obs Ω) :
    mass (weight p s R r) (support s R m) (vec (copiesOf m A) ⊔ atIdx r R) f =
    mass p s R (f r) * ∏ i, (mass p s (A ⊔ R) (f i) / mass p s R (f r)) := by
  unfold mass
  rw [cell_formula s R A r hf]
  apply restrict_product p s R r (f r)
  intro i
  rw [cell_eq s ((mem.mp hf).2 r i)]
  exact cell_mono (Subset.refl _) le_sup_right _

def model (hp : ∀ i, 0 < p i) (s : Finset Ω) (R : Obs Ω) (r : Fin m) :=
  finite (pos hp s R r) (support s R m)

lemma independent (hp : ∀ i, 0 < p i) (s : Finset Ω) (R : Obs Ω) (r : Fin m) (A : Obs Ω) :
    (model hp s R r).C (vec (copiesOf m A)) (atIdx r R) =
      ∑ i, (model hp s R r).C (atIdx i A) (atIdx r R) := by
  let t := support s R m
  let q := weight p s R r
  have ht (i : Fin m) : (model hp s R r).C (atIdx i A) (atIdx r R) =
      (finite hp s).C A R := by
    apply (marginal hp s R r i).conditional hp (pos hp s R r) (by intros; rfl)
    intro f hf g hg
    change same R (f r) (g r) ↔ same R (f i) (g i)
    exact ⟨fun e => same_trans ((mem.mp hf).2 i r) (same_trans e ((mem.mp hg).2 r i)),
      fun e => same_trans ((mem.mp hf).2 r i) (same_trans e ((mem.mp hg).2 i r))⟩
  simp_rw [ht]
  have eq (U : Obs (Fin m → Ω)) :
      (model hp s R r).C U (atIdx r R) = ∑ f ∈ t, loss q t U (atIdx r R) f := chain ..
  rw [eq]
  have eb (i : Fin m) : (finite hp s).C A R =
      ∑ f ∈ t, q f * (log (mass p s R (f i)) - log (mass p s (A ⊔ R) (f i))) := by
    apply Eq.trans (chain p s A R)
    exact ((marginal hp s R r i).integral fun x =>
      log (mass p s R x) - log (mass p s (A ⊔ R) x)).symm
  apply Eq.trans _ (Finset.sum_congr (s₁ := univ) rfl (fun i _ => (eb i).symm))
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  have hm : mass q t (atIdx r R) f = mass p s R (f r) :=
    (marginal hp s R r r).mass_eq (by intros; rfl) hf
  have h1 := positive hp R ((mem.mp hf).1 r)
  have h2 (i) := positive hp (A ⊔ R) ((mem.mp hf).1 i)
  have hx (i) : mass p s R (f i) = mass p s R (f r) := by
    unfold mass; rw [cell_eq s ((mem.mp hf).2 i r)]
  rw [loss,hm,← mul_sum]
  have ha : mass q t (vec (copiesOf m A) ⊔ atIdx r R) f =
      mass p s R (f r) * ∏ i, (mass p s (A ⊔ R) (f i) / mass p s R (f r)) :=
    product_formula p r hf A
  rw [ha,Real.log_mul h1.ne' (prod_pos fun i _ => div_pos (h2 i) h1).ne',
    Real.log_prod (fun i _ => (div_pos (h2 i) h1).ne'),sub_add_cancel_left, ← sum_neg_distrib]
  apply congrArg (q f * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (h2 i).ne' h1.ne',hx i,neg_sub]

end Secrets.Conditional
