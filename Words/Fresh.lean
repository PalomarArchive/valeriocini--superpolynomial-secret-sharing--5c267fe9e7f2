module

public import Words.Append

@[expose] public section

/-! The new message is sampled with fresh coins. Conditional on the
sampler input, even the entire previous outcome reveals nothing further
about the message. This remains true on every event in the old space. -/
noncomputable section
namespace Secrets
open Finset Shannon Conditional
open scoped Classical

variable {Ω : Type}

def Reads (s : Finset Ω) (A B : Obs Ω) := ∀ i ∈ s, ∀ j ∈ s, same B i j → same A i j

lemma reads_of_le {A B : Obs Ω} (s : Finset Ω) (h : A ≤ B) : Reads s A B :=
  fun _ _ _ _ => same_anti h

namespace Append

variable {m : ℕ} {p : Ω → ℝ} {v u : Finset Ω} {R A : Obs Ω} {r : Fin m}
    {f : Fin m → Ω}

def extra (r : Fin m) (Z : Obs Ω) := joinOn (copiesOf m Z) (univ.erase r)

def parts (v u : Finset Ω) (R A Z : Obs Ω) (r : Fin m) (f : Fin m → Ω) :=
  fun j => if j = r then cell v A (f r) else cell u (Z ⊔ R) (f j)

lemma cell_parts (h : Reads v R A) (hf : f ∈ lifted v u R r) (Z : Obs Ω) :
    cell (lifted v u R r) (extra r Z ⊔ atIdx r A) f =
    Fintype.piFinset (parts v u R A Z r f) := by
  obtain ⟨hr,_,he⟩ := mem.mp hf
  ext g
  rw [cell, mem_filter]
  simp only [mem,same_sup,extra,same_join,mem_erase,mem_univ,and_true,
    copiesOf,atIdx,same_pull,Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨gr,gu,ge⟩,hz,ha⟩ j
    by_cases hj : j = r
    · simpa only [parts,hj,↓reduceIte,cell,mem_filter] using And.intro gr ha
    · rw [parts,if_neg hj]
      exact mem_filter.mpr ⟨gu j hj,hz j hj,same_trans (he j r)
        (same_trans (h _ hr _ gr ha) (ge r j))⟩
  · intro hg
    have g1 : g r ∈ cell v A (f r) := by simpa [parts] using hg r
    have g2 (j) (hj : j ≠ r) : g j ∈ cell u (Z ⊔ R) (f j) := by
      simpa [parts,hj] using hg j
    obtain ⟨gr,ha⟩ := mem_filter.mp g1
    have ge (j) : same R (f j) (g j) := by
      by_cases hj : j = r
      · subst j; exact h _ hr _ gr ha
      · exact (same_sup ..).mp (mem_filter.mp (g2 _ hj)).2 |>.2
    exact ⟨⟨gr,fun j hj => (mem_filter.mp (g2 _ hj)).1,
      fun i j => same_trans (same_symm (ge i)) (same_trans (he i j) (ge j))⟩,
      fun j hj => ((same_sup ..).mp (mem_filter.mp (g2 _ hj)).2).1,ha⟩

def ratio (p : Ω → ℝ) (u : Finset Ω) (R Z : Obs Ω) (r : Fin m) (f : Fin m → Ω) :=
  ∏ j ∈ univ.erase r, (mass p u (Z ⊔ R) (f j) / mass p u R (f r))

theorem conditional_mass (hp : ∀ i, 0 < p i) (hc : Covers v u R) (h : Reads v R A)
    (hf : f ∈ lifted v u R r) (Z : Obs Ω) :
    mass (density p u R r) (lifted v u R r) (extra r Z ⊔ atIdx r A) f =
      mass p v A (f r) * ratio p u R Z r f := by
  let a := parts v u R A Z r f
  let b := mass p u R (f r)
  have hr := (mem.mp hf).1
  have hb : 0 < b := cover_pos hp hc hr
  have e : cell (lifted v u R r) (extra r Z ⊔ atIdx r A) f = Fintype.piFinset a :=
    cell_parts h hf Z
  change (∑ g ∈ cell _ _ _, density p u R r g) = _
  rw [e]
  calc
    _ = ∑ g ∈ Fintype.piFinset a, b * (∏ j, p (g j)/b) := by
      apply sum_congr rfl
      intro g hg
      have ha : g r ∈ cell v A (f r) := by simpa [a,parts] using Fintype.mem_piFinset.mp hg r
      have he := h _ hr _ (mem_filter.mp ha).1 (mem_filter.mp ha).2
      have h' : mass p u R (g r) = b := by unfold b mass; rw [cell_eq u he]
      rw [← h']
      exact as_product (by rwa [h']) rfl
    _ = _ := by
      rw [← mul_sum, ← Finset.prod_univ_sum a (fun _ y => p y/b)]
      simp only [← sum_div]
      rw [← Finset.mul_prod_erase _ (fun j => (∑ y ∈ a j,p y)/b) (mem_univ r),
          ← mul_assoc, mul_div_cancel₀ _ hb.ne']
      congr 1
      · simp [a,parts,mass]
      · apply prod_congr rfl
        intro j hj
        simp [a,parts,(mem_erase.mp hj).1,mass,b]

lemma conditional_loss (hp : ∀ i, 0 < p i) (hc : Covers v u R) (h : Reads v R A)
    (hf : f ∈ lifted v u R r) (Z : Obs Ω) :
    loss (density p u R r) (lifted v u R r) (extra r Z) (atIdx r A) f =
    density p u R r f * (-Real.log (ratio p u R Z r f)) := by
  have e : mass (density p u R r) (lifted v u R r) (atIdx r A) f = mass p v A (f r) :=
    (original hp hc r).mass_eq (by intros; rfl) hf
  have hr := (mem.mp hf).1
  have hb := cover_pos hp hc hr
  have hpos : 0 < ratio p u R Z r f := by
    apply prod_pos
    intro i hi
    exact div_pos (positive hp _ ((mem.mp hf).2.1 i (mem_erase.mp hi).1)) hb
  rw [loss,e,conditional_mass hp hc h hf Z,Real.log_mul (positive hp _ hr).ne' hpos.ne',
    sub_add_cancel_left]

theorem fresh (hp : ∀ i, 0 < p i) (hc : Covers v u R) (h : Reads v R A)
    (r : Fin m) (Z : Obs Ω) :
    (extended hp v u R r).C (extra r Z) (atIdx r A) =
      (extended hp v u R r).C (extra r Z) (atIdx r R) := by
  simp only [extended,Entropy.C,finite,chain]
  apply sum_congr rfl
  intro f hf
  rw [conditional_loss hp hc h hf,conditional_loss hp hc (reads_of_le _ le_rfl) hf]

theorem independent_old (hp : ∀ i, 0 < p i) (hc : Covers v u R) (h : Reads v R A)
    (r : Fin m) (S T B : Obs Ω) :
    (extended hp v u R r).I (message (copiesOf m S) (copiesOf m T) r)
      (atIdx r B) (atIdx r A) = 0 := by
  have h' : Reads v R (B ⊔ A) :=
    fun i hi j hj e => h i hi j hj ((same_sup ..).mp e).2
  exact sub_eq_zero.mpr ((fresh hp hc h r (S ⊔ T)).trans (fresh hp hc h' r (S ⊔ T)).symm)

end Append
end Secrets
