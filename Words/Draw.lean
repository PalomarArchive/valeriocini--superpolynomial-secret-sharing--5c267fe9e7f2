module

public import Words.Slices
public import Words.Symmetry

@[expose] public section

/-! Independent seeds for the two tests and the local coordinates of (9).
For a fixed letter a the permutation in that letter's coordinates stores
the data at all u slots. Its mask is r_a. -/
noncomputable section
namespace Secrets.Trial
open Finset Block
open scoped Classical

variable {α : Type} {l : ℕ}

def reindex (e : Bits l ≃ Slot α) (a v : α) : Equiv.Perm (Coins α l) :=
  let τ := Equiv.swap (u v) (t a)
  { toFun := fun x => (x.1 * τ, r e x.1 x.2.1 a, x.2.2)
    invFun := fun x => (x.1 * τ, r e (x.1 * τ) x.2.1 a, x.2.2)
    left_inv := by
      rintro ⟨π,c,k⟩
      simp only [τ,mul_assoc,Equiv.swap_mul_self,mul_one,Prod.mk.injEq,true_and,and_true]
      exact (Base.xorEquiv (e.symm (π (t a)))).left_inv c
    right_inv := by
      rintro ⟨π,c,k⟩
      simp only [τ,mul_assoc,Equiv.swap_mul_self,mul_one,Prod.mk.injEq,true_and,and_true]
      exact (Base.xorEquiv (e.symm ((π * Equiv.swap (u v) (t a)) (t a)))).left_inv c }

lemma data_eq (e : Bits l ≃ Slot α) (a v b : α) (x : Coins α l) :
    (reindex e a v x).1 (u b) = data x.1 v a b := by
  change x.1 (Equiv.swap (u v) (t a) (u b)) = _
  by_cases h : b = v
  · simp [data,mark,h]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [u,h]) (by simp [u,t])]
    simp [data,mark,h]

lemma reserve_eq (e : Bits l ≃ Slot α) (a v b : α) (x : Coins α l) :
    (reindex e a v x).1 (z b) = x.1 (z b) := by
  change x.1 (Equiv.swap (u v) (t a) (z b)) = _
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [u,z]) (by simp [z,t])]

abbrev Draw (W : Words) (l : ℕ) := W.Seed × Inputs W × Inputs W × ArrayCoins W l
abbrev Party (W : Words) (l : ℕ) := ((W.I × W.I) × Row l) × Slot W.A
abbrev Table (W : Words) (l : ℕ) := W.I → Coins W.A l

variable {W : Words}
def outer (c : Draw W l) := c.1
def anti (i : W.I) (c : Draw W l) := c.2.1 i
def inner (i : W.I) (c : Draw W l) := c.2.2.1 i
def raw (i : W.I) (c : Draw W l) : Table W l := fun j => c.2.2.2 (i,j)
def letter (i : W.I) (c : Draw W l) := W.get c.1 i
def rowCoins (i : W.I) (c : Draw W l) := (anti i c,raw i c)

def view (e : Bits l ≃ Slot W.A) (p : W.Party) (c : Draw W l) : Table W l :=
  fun j => reindex e p.2 (W.get (anti p.1 c) j) (raw p.1 c j)

def rotate {ι β : Type} (i : ι) (σ : Equiv.Perm β) : Equiv.Perm (ι → β) where
  toFun x j := if j = i then σ (x j) else x j
  invFun x j := if j = i then σ.symm (x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

def rotateU (σ : Equiv.Perm W.Seed) : Equiv.Perm (Draw W l) :=
  Equiv.prodCongr σ (Equiv.refl _)

def rotateQ (i : W.I) (σ : Equiv.Perm W.Seed) : Equiv.Perm (Draw W l) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (rotate i σ) (Equiv.refl _)))

def switch (e : Bits l ≃ Slot W.A) (p : W.Party) (σ : Equiv.Perm W.Seed)
    (c : Draw W l) : Draw W l :=
  (c.1,rotate p.1 σ c.2.1,c.2.2.1,fun k =>
    if k.1 = p.1 then (reindex e p.2 (W.get (σ (anti p.1 c)) k.2)).symm (view e p c k.2)
    else c.2.2.2 k)

@[simp] lemma switch_anti (e : Bits l ≃ Slot W.A) (p : W.Party) (σ : Equiv.Perm W.Seed)
    (c : Draw W l) : anti p.1 (switch e p σ c) = σ (anti p.1 c) := by
  simp [switch,anti,rotate]

@[simp] lemma switch_view (e : Bits l ≃ Slot W.A) (p : W.Party) (σ : Equiv.Perm W.Seed)
    (c : Draw W l) : view e p (switch e p σ c) = view e p c := by
  funext j
  rw [view,switch_anti]
  change reindex _ _ _ (if p.1 = p.1 then _ else _) = _
  rw [if_pos rfl, Equiv.apply_symm_apply]

lemma undo (e : Bits l ≃ Slot W.A) (p : W.Party) (σ : Equiv.Perm W.Seed)
    (c : Draw W l) : switch e p σ.symm (switch e p σ c) = c := by
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · exact (rotate p.1 σ).symm_apply_apply _
  refine Prod.ext ?_ ?_
  · rfl
  funext k
  rcases k with ⟨i,j⟩
  by_cases h : i = p.1
  · subst i
    rw [switch]
    dsimp only
    rw [if_pos rfl,switch_anti,Equiv.symm_apply_apply,switch_view,view,Equiv.symm_apply_apply]
    rfl
  · simp [switch,h]

def rotateV (e : Bits l ≃ Slot W.A) (p : W.Party) (σ : Equiv.Perm W.Seed) :
    Equiv.Perm (Draw W l) where
  toFun := switch e p σ
  invFun := switch e p σ.symm
  left_inv := undo e p σ
  right_inv := undo e p σ.symm

def plusWord (e : Bits l ≃ Slot W.A) (c : Draw W l) :=
  plusSeed W e c.1 c.2.2.1 c.2.1 c.2.2.2
def minusWord (e : Bits l ≃ Slot W.A) (q : W.Seed) (c : Draw W l) :=
  minusSeed W e q c.2.1 c.2.2.2

theorem avg_plus [Nonempty W.A] (e : Bits l ≃ Slot W.A) (F : (step W l e).Seed → ℝ) :
    avg (fun c => F (plusWord e c)) = avg F := by
  rw [avg_prod]
  simp only [avg_prod,plusWord]
  rw [avg_comm]
  exact (congrArg avg (funext fun V => plus_law W e F V)).trans (avg_const _)

theorem avg_minus [Nonempty W.A] (e : Bits l ≃ Slot W.A) (F : (step W l e).Seed → ℝ) :
    avg (fun q => avg fun c => F (minusWord e q c)) = avg F := by
  simp only [avg_prod,minusWord,avg_const]
  exact minus_law W e F

def order (W : Words) := Fintype.equivFin W.I
def rank (W : Words) (i : W.I) := (order W i).val

lemma lt_width (W : Words) (i : W.I) : rank W i < Fintype.card W.I := (order W i).isLt
lemma rank_inj (W : Words) : Function.Injective (rank W) :=
  Fin.val_injective.comp (order W).injective

end Secrets.Trial
