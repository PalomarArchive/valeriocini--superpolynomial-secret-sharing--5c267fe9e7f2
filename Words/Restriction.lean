module

public import Words.Select

@[expose] public section

/-! Entropy on a restricted event. There is no renormalisation, so
splitting an observation into disjoint events gives an ordinary sum. -/
noncomputable section
namespace Secrets
open Finset Shannon
open scoped Classical
variable {Ω ι : Type} {p : Ω → ℝ} {s : Finset Ω} {A B C : Obs Ω}

theorem Reads.sup {X Y : Obs Ω} (h : Reads s A X) (k : Reads s B Y) :
    Reads s (A ⊔ B) (X ⊔ Y) :=
  fun i hi j hj e => ⟨h i hi j hj ((same_sup ..).mp e).1,k i hi j hj ((same_sup ..).mp e).2⟩

theorem Reads.trans {X : Obs Ω} (h : Reads s A B) (k : Reads s B X) : Reads s A X :=
  fun i hi j hj e => h i hi j hj (k i hi j hj e)

theorem Reads.weaken {X : Obs Ω} (h : Reads s A B) (k : B ≤ X) : Reads s A X :=
  h.trans (reads_of_le _ k)

theorem Reads.eq_C (h : Reads s A B) (hp : ∀ i, 0 < p i) (X : Obs Ω) :
    (finite hp s).C X (A ⊔ B) = (finite hp s).C X B := by
  apply (Append.id_maps (p := p) (t := s) (q := p) (fun _ _ => rfl)).conditional hp hp
  · intros; rfl
  · intro i hi j hj
    exact ⟨fun e => ((same_sup ..).mp e).2,fun e => ⟨h i hi j hj e,e⟩⟩

theorem Reads.anti (h : Reads s A B) (hp : ∀ i, 0 < p i) (X : Obs Ω) :
    (finite hp s).C X B ≤ (finite hp s).C X A :=
  (h.eq_C hp X).symm.trans_le ((finite hp s).C_anti _ le_sup_left)

theorem Reads.mono_I (h : Reads s A B) (hp : ∀ i, 0 < p i) (X J : Obs Ω) :
    (finite hp s).I X A J ≤ (finite hp s).I X B J :=
  sub_le_sub_left ((h.sup (reads_of_le _ le_rfl)).anti hp X) _

lemma eq_on (hp : ∀ i, 0 < p i) {X Y : Obs Ω}
    (h : ∀ i ∈ s, ∀ j ∈ s, same A i j ↔ same X i j)
    (k : ∀ i ∈ s, ∀ j ∈ s, same B i j ↔ same Y i j) :
    (finite hp s).C A B = (finite hp s).C X Y :=
  (Append.id_maps (p := p) (t := s) (q := p) (fun _ _ => rfl)).conditional hp hp h k

lemma split_C (hp : ∀ i, 0 < p i) [Fintype ι] [DecidableEq ι] (f : Ω → ι)
    (X Y : Obs Ω) (h : Reads s (observe f) Y) :
    (finite hp s).C X Y = ∑ b, (finite hp (s.filter fun i => f i = b)).C X Y := by
  rw [C_eq,← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro b _
  rw [C_eq]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  have he (A : Obs Ω) (ha : Y ≤ A) : cell (s.filter fun j => f j = b) A i = cell s A i := by
    ext j
    simp only [cell,mem_filter]
    constructor
    · exact fun g => ⟨g.1.1,g.2⟩
    · rintro ⟨hj,hj'⟩
      have hh : f i = f j := h _ hi _ hj (same_anti ha hj')
      exact ⟨⟨hj,hh.symm.trans hb⟩,hj'⟩
  simp only [loss,mass,he Y le_rfl,he (X ⊔ Y) le_sup_right]

lemma split_I (hp : ∀ i, 0 < p i) [Fintype ι] [DecidableEq ι] (f : Ω → ι)
    (X Y Z : Obs Ω) (h : Reads s (observe f) Z) :
    (finite hp s).I X Y Z = ∑ b, (finite hp (s.filter fun i => f i = b)).I X Y Z := by
  simp only [Entropy.I,sum_sub_distrib]
  rw [split_C hp f X Z h,split_C hp f X _ (h.weaken le_sup_right)]

lemma scale_C (hp : ∀ i, 0 < p i) [DecidableEq ι] (f : Ω → ι)
    (b : ι) (X Y : Obs Ω) (h : (finite hp s).I (X ⊔ Y) (observe f) ⊥ = 0) :
    (finite hp (s.filter fun i => f i = b)).C X Y =
      ((∑ j ∈ s with f j = b, p j) / ∑ j ∈ s,p j) * (finite hp s).C X Y := by
  rw [C_eq,C_eq]
  let g := fun j => Real.log (mass p s Y j) - Real.log (mass p s (X ⊔ Y) j)
  have hg (i j) (he : same (X ⊔ Y) i j) : g i = g j := by
    unfold g mass
    rw [cell_eq s he,cell_eq s ((same_sup ..).mp he).2]
  apply Eq.trans _ (independent_integral hp f h b g hg)
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  have he (A : Obs Ω) : cell (s.filter fun j => f j = b) A i = cell s (A ⊔ observe f) i := by
    ext j; simp [cell,hb,eq_comm,and_assoc,and_comm,and_left_comm]
  apply Eq.trans _ (loss_of_independent hp h hi)
  simp only [loss,mass,he,sup_assoc]

lemma scale_I (hp : ∀ i, 0 < p i) [DecidableEq ι] (f : Ω → ι)
    (b : ι) (X Y Z : Obs Ω) (h : (finite hp s).I (X ⊔ (Y ⊔ Z)) (observe f) ⊥ = 0) :
    (finite hp (s.filter fun i => f i = b)).I X Y Z =
      ((∑ j ∈ s with f j = b,p j) / ∑ j ∈ s,p j) * (finite hp s).I X Y Z := by
  rw [Entropy.I,Entropy.I,mul_sub,scale_C hp f b X _ h,
    scale_C hp f b X _ (indep_sub h (sup_le_sup le_rfl le_sup_right) le_rfl)]

end Secrets
