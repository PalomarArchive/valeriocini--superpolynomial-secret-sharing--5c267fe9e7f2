module

public import Words.Fresh
public import Words.Composition

@[expose] public section

/-! Conditional independence of a family of messages. An input may be
shared by many messages. Each new message uses its own private randomness.
The invariant also proves the simulation inequality for any subset. -/
noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {V : Type} [SemilatticeSup V] [OrderBot V] {ι : Type} [Fintype ι]

def Local (E : Entropy V) (M B : ι → V) (P : V) :=
  ∀ i, E.C (M i) (joinOn M {i}ᶜ ⊔ P) = E.C (M i) (B i)

namespace Local
variable {E : Entropy V} {M B : ι → V} {P : V} (h : Local E M B P)
include h

theorem squeeze (i : ι) {U : V} (lo : B i ≤ U) (hi : U ≤ joinOn M {i}ᶜ ⊔ P) :
    E.C (M i) U = E.C (M i) (B i) :=
  le_antisymm (E.C_anti _ lo) ((h i).symm.trans_le (E.C_anti _ hi))

theorem simulate (s : Finset ι) {A X : V} (ha : A ≤ P) (hx : X ≤ P)
    (u : ∀ i ∈ s, B i ≤ A) : E.I (joinOn M s) X A = 0 := by
  apply le_antisymm _ (E.I_nonneg ..)
  apply le_trans (E.chain_bound X A s (fun _ => 0) _)
  · simp
  intro i hi v _ hn
  have hb : joinOn M v ≤ joinOn M {i}ᶜ := by
    apply join_mono
    intro j hj
    exact mem_compl.mpr (fun hh => hn ((mem_singleton.mp hh) ▸ hj))
  have hl := le_sup_of_le_right (a := joinOn M v) (u i hi)
  have he := sup_le_sup hb ha
  have he' : X ⊔ (joinOn M v ⊔ A) ≤ joinOn M {i}ᶜ ⊔ P :=
    sup_le (le_sup_of_le_right hx) he
  rw [Entropy.I,h.squeeze i hl he,h.squeeze i (le_sup_of_le_right hl) he',sub_self]

theorem privacy (s : Finset ι) {A X Q : V} (ha : A ≤ P) (hx : X ≤ P)
    (hq : Q ≤ A) (u : ∀ i ∈ s, B i ≤ A) :
    E.C X A ≤ E.C X (joinOn M s ⊔ Q) := by
  have e := h.simulate s ha hx u
  rw [Entropy.I_comm,Entropy.I] at e
  exact (sub_eq_zero.mp e).trans_le (E.C_anti _ (sup_le_sup le_rfl hq))

theorem cost (i : ι) {Q A Y : V} (hq : Q ≤ P) (ha : A ≤ Q)
    (hb : B i ≤ Y ⊔ A) (hy : Y ≤ P) :
    E.I (M i) (joinOn M {i}ᶜ) Q ≤ E.I (M i) Y A := by
  have e := h.squeeze i hb (le_sup_of_le_right (sup_le hy (ha.trans hq)))
  rw [Entropy.I,Entropy.I,e,← h i]
  exact sub_le_sub (E.C_anti _ ha) (E.C_anti _ (sup_le_sup le_rfl hq))

end Local

variable {Ω Ξ : Type} {p : Ω → ℝ} {q : Ξ → ℝ} {v : Finset Ω} {t : Finset Ξ}
    {f : Ξ → Ω}

/-- An existing family stays local after projection and the insertion of
a fresh message. The input of the new message is determined by the public
coins, dealer variables and original shares in P. -/
theorem local_update (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hf : Shannon.Maps q t p v f) (M B : ι → Obs Ω) (P : Obs Ω)
    (old : Local (Shannon.finite hp v) M B P) (k : ι) (N : Obs Ξ)
    (inputs : ∀ j, B j ≤ P)
    (fresh : ∀ A : Obs Ω, (Shannon.finite hq t).I N (pull f A) (pull f (B k)) = 0) :
    Local (Shannon.finite hq t) (fun j => if j = k then N else pull f (M j))
      (fun j => pull f (B j)) (pull f P) := by
  have input := inputs k
  let E := Shannon.finite hq t
  let M' := fun j => if j = k then N else pull f (M j)
  have hnew {A : Obs Ω} (ha : B k ≤ A) : E.C N (pull f A) = E.C N (pull f (B k)) := by
    have hh := fresh A
    rw [Entropy.I,← pull_sup,sup_eq_left.mpr ha,sub_eq_zero] at hh
    exact hh.symm
  have indep {A : Obs Ω} (ha : B k ≤ A) (X : Obs Ω) :
      E.C (pull f X) (N ⊔ pull f A) = E.C (pull f X) (pull f A) := by
    have h : E.I N (pull f X) (pull f A) = 0 := by
      rw [Entropy.I,← pull_sup,hnew ha,hnew (le_sup_of_le_right ha),sub_self]
    rw [Entropy.I_comm,Entropy.I,sub_eq_zero] at h
    exact h.symm
  intro i
  change E.C (M' i) (joinOn M' {i}ᶜ ⊔ pull f P) = E.C (M' i) (pull f (B i))
  have he : joinOn M' {i}ᶜ ≤ N ⊔ pull f (joinOn M {i}ᶜ) := by
    rw [pull_join]
    apply join_le
    intro j hj
    dsimp only [M']
    split
    · exact le_sup_left
    · exact le_sup_of_le_right (part_le (X := fun j => pull f (M j)) hj)
  by_cases hik : i = k
  · subst i
    rw [show M' k = N by simp [M']]
    have h0 : joinOn M' {k}ᶜ ≤ pull f (joinOn M {k}ᶜ) := by
      rw [pull_join]
      apply join_le
      intro j hj
      have hne : j ≠ k := fun h => mem_compl.mp hj (mem_singleton.mpr h)
      simpa only [M',hne,↓reduceIte] using part_le (X := fun j => pull f (M j)) hj
    have lo : pull f (B k) ≤ pull f P := by
      apply Setoid.le_def.mpr
      exact fun {_ _} h => same_anti input h
    apply le_antisymm (E.C_anti _ (le_sup_of_le_right lo))
    exact (hnew (le_sup_of_le_right (a := joinOn M {k}ᶜ) input)).symm.trans_le
      (E.C_anti _ (sup_le_sup h0 le_rfl))
  · rw [show M' i = pull f (M i) by simp [M',hik]]
    have lo : B i ≤ P := inputs i
    have h0 : pull f (B i) ≤ pull f P := by
      apply Setoid.le_def.mpr
      exact fun {_ _} h => same_anti lo h
    apply le_antisymm (E.C_anti _ (le_sup_of_le_right h0))
    apply le_trans _ (E.C_anti _ (sup_le_sup he (le_refl (pull f P))))
    rw [sup_assoc,← pull_sup,indep (le_sup_of_le_right input)]
    unfold E
    rw [hf.projected hp hq,hf.projected hp hq,old]

end Secrets
