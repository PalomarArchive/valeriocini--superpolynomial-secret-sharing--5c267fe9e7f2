module

public import Words.Product
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-! Exchangeability of the conditional product, and the full Lemma 4
for a finite restriction of any weighted source. -/
noncomputable section
namespace Secrets.Conditional
open Finset Shannon
open scoped Classical

variable {Ω ι : Type} [Fintype ι] {m : ℕ} {p : Ω → ℝ} {s : Finset Ω} {R : Obs Ω}
    {r : Fin m}

def perm (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m → Ω) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := by ext; simp
  right_inv f := by ext; simp

lemma perm_mem (σ : Equiv.Perm (Fin m)) (f : Fin m → Ω) :
    perm σ f ∈ support s R m ↔ f ∈ support s R m := by
  simp only [mem,perm,Equiv.coe_fn_mk,Function.comp_apply]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.1 (σ.symm i),
      fun i j => by simpa using h.2 (σ.symm i) (σ.symm j)⟩
  · exact fun h => ⟨fun i => h.1 _,fun i j => h.2 _ _⟩

lemma perm_maps (p : Ω → ℝ) (s : Finset Ω) (R : Obs Ω) (r : Fin m)
    (σ : Equiv.Perm (Fin m)) :
    Maps (weight p s R r) (support s R m) (weight p s R r) (support s R m) (perm σ) := by
  apply maps_equiv _ (perm_mem σ)
  intro f hf
  obtain ⟨hs,he⟩ := mem.mp hf
  have hm : mass p s R (f (σ r)) = mass p s R (f r) := by
    unfold mass; rw [cell_eq s (he _ _)]
  simp only [weight,perm,Equiv.coe_fn_mk,Function.comp_apply,hs,↓reduceIte,hm]
  exact congrArg (mass p s R (f r) * ·) (Equiv.prod_comp σ fun i => p (f i) / mass p s R (f r))

def published (Y : ι → Obs Ω) (r : Fin m) := fun j => atIdx r (Y j)

omit [Fintype ι] in
lemma pub_join (Y : ι → Obs Ω) (r : Fin m) (L : Finset ι) :
    joinOn (published Y r) L = atIdx r (joinOn Y L) := (pull_join ..).symm

lemma common {f g : Fin m → Ω} (hf : f ∈ support s R m) (hg : g ∈ support s R m)
    {A : Obs Ω} (h : A ≤ R) (i j : Fin m) :
    same A (f i) (g i) ↔ same A (f j) (g j) := by
  have e := same_anti h ((mem.mp hf).2 i j)
  have e' := same_anti h ((mem.mp hg).2 i j)
  exact ⟨fun u => same_trans (same_symm e) (same_trans u e'),
    fun u => same_trans e (same_trans u (same_symm e'))⟩

lemma single_copy (hp : ∀ i, 0 < p i) (s : Finset Ω) (r i : Fin m)
    (A T : Obs Ω) {B R : Obs Ω} (h : B ≤ R) :
    (model hp s R r).C (atIdx i A) (atIdx i T ⊔ atIdx r B) = (finite hp s).C A (T ⊔ B) := by
  apply (marginal hp s R r i).conditional hp (pos hp s R r) (by intros; rfl)
  intro f hf g hg
  exact and_congr Iff.rfl (common hf hg h r i)

lemma others (P Q : Fin m → Prop) (i r : Fin m) :
    ((∀ j, j ≠ i → P j) ∧ (∀ j, Q j)) ↔
    ((∀ j, j ≠ r → P (Equiv.swap i r j) ∧ Q (Equiv.swap i r j)) ∧ Q i) := by
  let σ := Equiv.swap i r
  have ne (j : Fin m) (h : j ≠ r) : σ j ≠ i := by
    simpa [σ] using σ.injective.ne h
  have ne' (j : Fin m) (h : j ≠ i) : σ j ≠ r := by
    simpa [σ] using σ.injective.ne h
  constructor
  · exact fun h => ⟨fun j hj => ⟨h.1 _ (ne j hj),h.2 _⟩,h.2 i⟩
  · rintro ⟨h,hi⟩
    constructor
    · intro j hj
      simpa [σ] using (h _ (ne' j hj)).1
    · intro j
      by_cases hj : j = i
      · exact hj.symm ▸ hi
      simpa [σ] using (h _ (ne' j hj)).2

lemma residual (hp : ∀ i, 0 < p i) (s : Finset Ω) (r i : Fin m)
    (S T : Obs Ω) {B R : Obs Ω} (h : B ≤ R) :
    (model hp s R r).C (atIdx i S)
      (joinOn (copiesOf m S) (univ.erase i) ⊔ (vec (copiesOf m T) ⊔ atIdx r B)) =
    (model hp s R r).C (atIdx r S)
      (message (copiesOf m S) (copiesOf m T) r ⊔ (atIdx r T ⊔ atIdx r B)) := by
  apply (perm_maps p s R r (Equiv.swap i r)).conditional (pos hp s R r) (pos hp s R r)
  · intro f _ g _
    simp [atIdx,perm]
  intro f hf g hg
  have e := common hf hg h r i
  simp only [same_sup,same_vec,same_join,mem_erase,mem_univ,and_true,
    copiesOf,message,pairVec,atIdx,same_pull,perm,Equiv.coe_fn_mk,Function.comp_apply,
    Equiv.swap_apply_right,e]
  rw [← and_assoc,← and_assoc]
  exact and_congr (others _ _ i r) Iff.rfl

set_option maxHeartbeats 1500000 in
theorem law (hp : ∀ i, 0 < p i) (s : Finset Ω) (r : Fin m) (Y : ι → Obs Ω)
    (K S T : Obs Ω) :
    CopyLaw (model hp s (vec Y ⊔ K) r) (published Y r) (atIdx r K)
      (copiesOf m S) (copiesOf m T) r := by
  let R := vec Y ⊔ K
  have hK : K ≤ R := le_sup_right
  have hL (L : Finset ι) : joinOn Y L ⊔ K ≤ R := sup_le_sup (join_mono (subset_univ _)) le_rfl
  have hr : vec (published Y r) ⊔ atIdx r K = atIdx r R := by
    unfold vec; rw [pub_join]; rfl
  have hs (U : Obs (Fin m → Ω)) (L : Finset ι) :
      splitView (published Y r) (atIdx r K) U L =
      U ⊔ atIdx r (joinOn Y L ⊔ K) := by
    rw [splitView,pub_join,sup_left_comm]; rfl
  constructor
  · rw [hr]; exact independent hp s _ r T
  · rw [hr]; exact independent hp s _ r (S ⊔ T)
  · intro i
    have e (j : Fin m) := single_copy hp s r j S ⊥ hK
    simpa only [atIdx,pull_bot,bot_sup_eq,copiesOf] using (e i).trans (e r).symm
  · intro i L
    rw [hs,hs]
    exact (single_copy hp s r i S T (hL L)).trans (single_copy hp s r r S T (hL L)).symm
  · intro i L
    rw [hs,hs]
    exact residual hp s r i S T (hL L)
  · intro i a L
    rw [pub_join]
    have h' : Y a ⊔ (joinOn Y L ⊔ K) ≤ R :=
      sup_le ((le_vec Y a).trans le_sup_left) (hL L)
    have e (j : Fin m) := single_copy hp s r j T ⊥ (hL L)
    have e' (j : Fin m) := single_copy hp s r j T ⊥ h'
    rw [Entropy.I_comm,Entropy.I_comm _ _ (copiesOf m T r),Entropy.I,Entropy.I]
    exact congrArg₂ (· - ·)
      (by simpa only [R,atIdx,pull_bot,bot_sup_eq,pull_sup,copiesOf] using (e i).trans (e r).symm)
      (by simpa only [R,published,atIdx,pull_bot,bot_sup_eq,pull_sup,copiesOf] using
        (e' i).trans (e' r).symm)

end Secrets.Conditional
