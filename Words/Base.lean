module

public import Words.Information
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {V : Type*} [SemilatticeSup V] [OrderBot V]

lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp, Fintype.card_congr e]

lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg,Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev, ← sum_mul, mul_assoc]

lemma sum_increments {α : Type*} [DecidableEq α] (F : Finset α → ℝ) (g : α → ℝ)
    (h : ∀ a s, a ∉ s → g a ≤ F (insert a s) - F s) (s : Finset α) :
    ∑ i ∈ s, g i ≤ F s - F ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [sum_insert ha]
    linarith [h a u ha]

namespace Base
variable {l : ℕ}
abbrev P (l : ℕ) := Row l × Bits l

def last (z : Bits l) : P l := (.inr (),z)
def bits (b : Bool) (i : Fin l ⊕ Fin l) : P l := (.inl i,fun _ => b)
def takeBit (r s : Bits l) : Fin l ⊕ Fin l → P l := fun i =>
  bits (Sum.elim r s i) i
def sel (r s : Bits l) : Finset (P l) := univ.image (takeBit r s)
def allBits (l : ℕ) : Finset (P l) :=
  univ.image (fun p : Bool × (Fin l ⊕ Fin l) => bits p.1 p.2)
def tailSet (u : Finset (Bits l)) : Finset (P l) := u.image last

theorem sel_le (r s : Bits l) : sel r s ⊆ allBits l := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨(Sum.elim r s i,i),mem_univ _,rfl⟩

theorem size (l : ℕ) : (allBits l).card ≤ 4*l := by
  apply card_image_le.trans
  simp
  omega

theorem disj (u : Finset (Bits l)) : Disjoint (allBits l) (tailSet u) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,hj⟩ := mem_image.mp hq
  simp [last,bits] at hj

theorem memWord (W : Words) (s : W.Seed) (p : W.Party) :
    p ∈ W.word s ↔ ∃ i, (i,W.get s i) = p := by simp [Words.word]

theorem word_eq (r s : Bits l) :
    (base l).word (r,s) = insert (last (mask r s)) (sel r s) := by
  ext (p : P l)
  suffices hh : (∃ i : Row l, ((i,block (fun b _ => b) (fun b _ => b) id r s i) : P l) = p) ↔
      (p : P l) ∈ insert (last (mask r s)) (sel r s) from (memWord (base l) (r,s) p).trans hh
  constructor
  · intro hp
    obtain ⟨i,rfl⟩ := hp
    rcases i with (i|i)|⟨⟩
    · exact mem_insert_of_mem (mem_image.mpr ⟨.inl i,mem_univ _,rfl⟩)
    · exact mem_insert_of_mem (mem_image.mpr ⟨.inr i,mem_univ _,rfl⟩)
    · exact mem_insert_self ..
  · intro hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨.inr (),rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    cases i with
    | inl i => exact ⟨.inl (.inl i),rfl⟩
    | inr i => exact ⟨.inl (.inr i),rfl⟩

theorem other (r s : Bits l) (u : Finset (Bits l)) (hu : mask r s ∉ u) :
    sel r s ∪ tailSet u ⊆ ((base l).word (flip r, flip s))ᶜ := by
  rw [word_eq,mask_flip]
  intro p hp
  apply mem_compl.mpr
  intro hq
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rcases mem_insert.mp hq with h|h
    · simp [takeBit,bits,last] at h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    have e : j = i := Sum.inl.inj (congrArg Prod.fst hj)
    subst j
    have h' := congrFun (congrArg Prod.snd hj)
    cases i with
    | inl i => simpa [takeBit,bits,flip] using h' i
    | inr i => simpa [takeBit,bits,flip] using h' i
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    rcases mem_insert.mp hq with h|h
    · have hzz : z = mask r s := congrArg Prod.snd h
      exact hu (hzz ▸ hz)
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    simp [takeBit,bits,last] at hj

def bothFlip (l : ℕ) : (Bits l × Bits l) ≃ (Bits l × Bits l) where
  toFun p := (flip p.1,flip p.2)
  invFun p := (flip p.1,flip p.2)
  left_inv p := by ext i <;> simp [flip]
  right_inv p := by ext i <;> simp [flip]

def xorEquiv (r : Bits l) : Bits l ≃ Bits l where
  toFun := mask r
  invFun := mask r
  left_inv s := by funext i; simp [mask]
  right_inv s := by funext i; simp [mask]

variable (E : Entropy V) (S : V) (X : P l → V) (J : V)

def diff (r s : Bits l) :=
  E.C S (joinOn X ((base l).word (flip r, flip s))ᶜ ⊔ J) -
  E.C S (joinOn X ((base l).word (r,s)) ⊔ J)

def potential (u : Finset (Bits l)) :=
  E.I (S ⊔ joinOn X (allBits l)) (joinOn X (tailSet u)) J

theorem incr (r s : Bits l) (u : Finset (Bits l)) (hu : mask r s ∉ u) :
    diff E S X J r s ≤ potential E S X J (insert (mask r s) u) - potential E S X J u := by
  have ha := E.C_anti S (sup_le_sup (join_mono (X := X) (other r s u hu)) (le_refl J))
  rw [join_union] at ha
  have hb := E.C_anti S (sup_le_sup (sup_le_sup (le_refl (X (last (mask r s))))
    (le_sup_left (a := joinOn X (sel r s)) (b := joinOn X (tailSet u)))) (le_refl J))
  unfold diff potential
  rw [word_eq r s,join_insert]
  have te : tailSet (insert (mask r s) u) = insert (last (mask r s)) (tailSet u) := image_insert ..
  rw [te,join_insert,E.I_chain',add_sub_cancel_right]
  apply le_trans (sub_le_sub ha hb)
  simp only [sup_assoc]
  apply (E.move_left S (X (last (mask r s))) (joinOn X (sel r s)) _).trans
  exact E.I_mono_left (sup_le_sup le_rfl (join_mono (sel_le r s))) _ _

theorem fixed (r : Bits l) (d : ℝ) (hd : 0 ≤ d) (h : E.Budget X J d) :
    avg (diff E S X J r) ≤ (E.C S J + (4*l:ℝ)*d) / (2:ℝ)^l := by
  rw [← avg_equiv (xorEquiv r) (diff E S X J r)]
  unfold avg
  rw [show (Fintype.card (Bits l) : ℝ) = 2^l by simp [Bits]]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he (z : Bits l) : mask r (xorEquiv r z) = z := (xorEquiv r).left_inv z
  refine (sum_increments (potential E S X J) (fun z => diff E S X J r (xorEquiv r z))
    (fun z u hu => ?_) univ).trans ?_
  · simpa only [he] using incr E S X J r (xorEquiv r z) u (by rwa [he])
  have b := E.coordinate h (allBits l) (disj univ) (disjoint_empty_right (s := allBits l))
  rw [join_empty,bot_sup_eq] at b
  rw [show potential E S X J ∅ = 0 by simp [potential,tailSet],sub_zero]
  unfold potential
  rw [E.I_chain]
  exact add_le_add ((E.I_le ..).trans (E.C_anti _ le_sup_right))
    (b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size l) hd))

theorem bound (d : ℝ) (hd : 0 ≤ d) (h : E.Budget X J d) :
    gap (base l) E S X J ≤ (E.C S J + (4*l:ℝ)*d) / (2:ℝ)^l := by
  let f := fun q : Bits l × Bits l => E.C S (joinOn X ((base l).word q)ᶜ ⊔ J)
  let g := fun q : Bits l × Bits l => E.C S (joinOn X ((base l).word q) ⊔ J)
  unfold gap
  have he (q : (base l).Seed) : ((base l).word q)ᶜ =
      (show Finset (P l) from (base l).word q)ᶜ := by
    have ee {α : Type} [Fintype α] (f g : DecidableEq α) (s : Finset α) :
        (letI := f; sᶜ) = (letI := g; sᶜ) := by rw [Subsingleton.elim f g]
    exact ee _ _ _
  simp only [he]
  change avg (fun q => f q - g q) ≤ _
  rw [avg_sub, ← avg_equiv (bothFlip l) f]
  rw [← avg_sub]
  change avg (fun q : Bits l × Bits l => diff E S X J q.1 q.2) ≤ _
  rw [avg_prod]
  exact (avg_mono (g := fun _ => _) (fun r => fixed E S X J r d hd h)).trans_eq (avg_const _)

end Base
end Secrets
