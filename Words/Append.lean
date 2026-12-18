module

public import Words.LemmaFour

@[expose] public section

/-! A message in (11) has to be present even when its outer letter was
not selected. Extend the whole distribution by samples from the restricted
distribution. On the event defining that restriction this is exactly the
conditional product from Lemma 4. -/
noncomputable section
namespace Secrets.Append
open Finset Fintype Conditional Shannon
open scoped Classical

variable {Ω : Type} {m : ℕ}

def lifted (v u : Finset Ω) (R : Obs Ω) (r : Fin m) :=
  (piFinset fun i : Fin m => if i = r then v else u).filter fun f => ∀ i j, same R (f i) (f j)

def density (p : Ω → ℝ) (u : Finset Ω) (R : Obs Ω) (r : Fin m) (f : Fin m → Ω) :=
  if 0 < mass p u R (f r) then
    p (f r) * ∏ j ∈ univ.erase r, (p (f j) / mass p u R (f r))
  else 1

def Covers (v u : Finset Ω) (R : Obs Ω) := ∀ x ∈ v, ∃ y ∈ u, same R x y

variable {p : Ω → ℝ} {s v u : Finset Ω} {R : Obs Ω} {r : Fin m} {f : Fin m → Ω}

theorem mem : f ∈ lifted v u R r ↔
    f r ∈ v ∧ (∀ i, i ≠ r → f i ∈ u) ∧ (∀ i j, same R (f i) (f j)) := by
  simp only [lifted,mem_filter,mem_piFinset]
  constructor
  · intro h
    exact ⟨by simpa using h.1 r,fun i hi => by simpa [hi] using h.1 i,h.2⟩
  · rintro ⟨hr,hu,h⟩
    exact ⟨fun i => by split; next hi => rwa [hi]
                       next hi => exact hu i hi,h⟩

lemma restrict_lift (v s u : Finset Ω) (R : Obs Ω) (r : Fin m) (hv : v ⊆ s) :
    (lifted s u R r).filter (fun f => f r ∈ v) = lifted v u R r := by
  ext f
  simp only [mem_filter,mem]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hv h.1,h.2⟩,h.1⟩⟩

theorem selected (u : Finset Ω) (R : Obs Ω) (r : Fin m) :
    lifted u u R r = support u R m := by simp [lifted,support]

lemma pos (hp : ∀ i, 0 < p i) (u : Finset Ω) (R : Obs Ω) (r : Fin m) :
    ∀ f, 0 < density p u R r f := by
  intro f
  unfold density
  split
  next h => exact mul_pos (hp _) (prod_pos fun i _ => div_pos (hp _) h)
  next => exact one_pos

lemma as_product {x : Ω} (hx : 0 < mass p u R x) (h : f r = x) :
    density p u R r f = mass p u R x * (∏ i, p (f i) / mass p u R x) := by
  rw [density,h,if_pos hx,← Finset.mul_prod_erase _ (fun j => p (f j)/mass p u R x)
    (mem_univ r), h,← mul_assoc,mul_div_cancel₀ _ hx.ne']

lemma equal_weight (hp : ∀ i, 0 < p i) (hf : f ∈ support u R m) (r : Fin m) :
    density p u R r f = weight p u R r f := by
  have hx := (Conditional.mem.mp hf).1 r
  rw [as_product (positive hp R hx) rfl,weight,if_pos hx]

lemma cover_pos (hp : ∀ i, 0 < p i) (hc : Covers v u R) {x : Ω} (hx : x ∈ v) :
    0 < mass p u R x := by
  obtain ⟨y,hy,hxy⟩ := hc x hx
  unfold mass
  rw [cell_eq u hxy]
  exact positive hp _ hy

lemma fiber (u : Finset Ω) (R : Obs Ω) (r : Fin m) {x : Ω} (hx : x ∈ v) :
    (lifted v u R r).filter (fun f => f r = x) =
    piFinset (fun j => if j = r then {x} else cell u R x) := by
  ext f
  simp only [mem_filter,mem,mem_piFinset]
  constructor
  · rintro ⟨⟨_,hu,he⟩,rfl⟩ j
    split
    next hj => simp [hj]
    next hj => exact mem_filter.mpr ⟨hu j hj,he r j⟩
  · intro h
    have hr : f r = x := by simpa using h r
    have hc (j) (hj : j ≠ r) : f j ∈ cell u R x := by simpa [hj] using h j
    have he (j) : same R x (f j) := by
      by_cases hj : j = r
      · simp [hj,hr]
      · exact (mem_filter.mp (hc j hj)).2
    exact ⟨⟨hr.symm ▸ hx,fun j hj => (mem_filter.mp (hc j hj)).1,
      fun i j => same_trans (same_symm (he i)) (he j)⟩,hr⟩

lemma original (hp : ∀ i, 0 < p i) (hc : Covers v u R) (r : Fin m) :
    Maps (density p u R r) (lifted v u R r) p v (fun f => f r) where
  mem _ hf := (mem.mp hf).1
  fiber x hx := by
    have hm := cover_pos hp hc hx
    let a := fun j => if j = r then ({x} : Finset Ω) else cell u R x
    rw [fiber u R r hx]
    calc
      _ = ∑ f ∈ piFinset a, mass p u R x * (∏ i, p (f i) / mass p u R x) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact as_product hm (by simpa [a] using mem_piFinset.mp hf r)
      _ = p x := by
        rw [← mul_sum, ← Finset.prod_univ_sum a (fun _ y => p y / mass p u R x)]
        rw [Finset.prod_eq_single r]
        · simp [a,mul_div_cancel₀ _ hm.ne']
        · intro j _ hj
          simp only [a,hj,↓reduceIte,← sum_div]
          exact div_self hm.ne'
        · simp

lemma id_maps {t : Finset Ω} {q : Ω → ℝ} (h : ∀ i ∈ t, p i = q i) : Maps p t q t id where
  mem _ hi := hi
  fiber x hx := by
    rw [Finset.sum_eq_single x]
    · exact h x hx
    · exact fun y hy h => (h (mem_filter.mp hy).2).elim
    · exact fun h => (h (mem_filter.mpr ⟨hx,rfl⟩)).elim

lemma agrees (hp : ∀ i, 0 < p i) (u : Finset Ω) (R : Obs Ω) (r : Fin m) :
    Maps (density p u R r) (lifted u u R r) (weight p u R r) (support u R m) id := by
  rw [selected]
  exact id_maps fun _ hx => equal_weight hp hx r

def extended (hp : ∀ i, 0 < p i) (v u : Finset Ω) (R : Obs Ω) (r : Fin m) :=
  finite (pos hp u R r) (lifted v u R r)

theorem conditional_law (hp : ∀ i, 0 < p i) (u : Finset Ω) (R : Obs Ω) (r : Fin m)
    (A B : Obs (Fin m → Ω)) :
    (extended hp u u R r).C A B = (model hp u R r).C A B :=
  (agrees hp u R r).conditional (Conditional.pos hp u R r) (pos hp u R r)
    (by intros; rfl) (by intros; rfl)

end Secrets.Append
