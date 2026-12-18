module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Construction 2. A seed is uniform. Every invocation of the inner sampler
has its own seed, and every block has two independent masks. -/

noncomputable section
namespace Secrets
open Fintype
open scoped Classical

abbrev Bits (l : ℕ) := Fin l → Bool
abbrev Row (l : ℕ) := (Fin l ⊕ Fin l) ⊕ Unit

def flip {l} (r : Bits l) : Bits l := fun i => !(r i)
def mask {l} (r s : Bits l) : Bits l := fun i => xor (r i) (s i)

@[simp] theorem mask_flip {l} (r s : Bits l) :
    mask (flip r) (flip s) = mask r s := by
  funext i
  simp only [mask, flip]
  cases r i <;> cases s i <;> rfl

theorem flip_of_disagree {l} (r s : Bits l) (h : ¬∃ i, r i = s i) : s = flip r := by
  funext i
  have he : r i ≠ s i := fun e => h ⟨i, e⟩
  simp only [flip]
  cases hr : r i <;> cases hs : s i <;> simp_all

def block {l} {α : Type} (f g : Bool → α) (e : Bits l → α) (r s : Bits l) :
    Row l → α
  | .inl (.inl i) => f (r i)
  | .inl (.inr i) => g (s i)
  | .inr _ => e (mask r s)

theorem block_intersects {l} {α : Type} (f g : Bool → α) (e : Bits l → α)
    (r s r' s' : Bits l) : ∃ i, block f g e r s i = block f g e r' s' i := by
  by_cases hr : ∃ i, r i = r' i
  · obtain ⟨i,h⟩ := hr
    exact ⟨.inl (.inl i), congrArg f h⟩
  by_cases hs : ∃ i, s i = s' i
  · obtain ⟨i,h⟩ := hs
    exact ⟨.inl (.inr i), congrArg g h⟩
  refine ⟨.inr (), ?_⟩
  simp only [block, flip_of_disagree r r' hr, flip_of_disagree s s' hs, mask_flip]

structure Words where
  I : Type
  A : Type
  Seed : Type
  [fi : Fintype I]
  [fa : Fintype A]
  [fs : Fintype Seed]
  [ns : Nonempty Seed]
  get : Seed → I → A
  meet : ∀ s t, ∃ i, get s i = get t i

attribute [instance] Words.fi Words.fa Words.fs Words.ns

def base (l : ℕ) : Words where
  I := Row l
  A := Bits l
  Seed := Bits l × Bits l
  get q := block (fun b _ => b) (fun b _ => b) id q.1 q.2
  meet _ _ := block_intersects _ _ _ _ _ _ _

def step (W : Words) (l : ℕ) (e : Bits l → W.A × Bool × Bool) : Words where
  I := (W.I × W.I) × Row l
  A := W.A × Bool × Bool
  Seed := W.Seed × (W.I → W.Seed) × (W.I × W.I → Bits l × Bits l)
  get q p :=
    block (fun b => (W.get q.1 p.1.1,b,false))
      (fun b => (W.get (q.2.1 p.1.1) p.1.2,b,false)) e
      (q.2.2 p.1).1 (q.2.2 p.1).2 p.2
  meet q t := by
    obtain ⟨i,hi⟩ := W.meet q.1 t.1
    obtain ⟨j,hj⟩ := W.meet (q.2.1 i) (t.2.1 i)
    obtain ⟨z,hz⟩ := block_intersects (fun b => (W.get t.1 i,b,false))
      (fun b => (W.get (t.2.1 i) j,b,false)) e
      (q.2.2 (i,j)).1 (q.2.2 (i,j)).2 (t.2.2 (i,j)).1 (t.2.2 (i,j)).2
    exact ⟨((i,j),z), by simp only [hi,hj]; exact hz⟩

def width (a : ℕ) : ℕ → ℕ
  | 0 => 2 * (2*a) + 1
  | k+1 => width a k ^ 2 * (2 * (2*a + 2*k + 2) + 1)

theorem width_pos (a k : ℕ) : 0 < width a k := by
  induction k with
  | zero => simp [width]
  | succ k ih => rw [width]; positivity

theorem alph_step {W : Words} {l} (h : card W.A = 2^l) :
    card (W.A × Bool × Bool) = 2^(l+2) := by
  simp [h, pow_add]

def code {W : Words} {l} (h : card W.A = 2^l) :
    Bits (l+2) ≃ W.A × Bool × Bool :=
  equivOfCardEq (by rw [alph_step h]; simp [Bits])

def familyAux (a : ℕ) : (k : ℕ) → {W : Words // card W.A = 2^(2*a + 2*k) ∧
    card W.I = width a k}
  | 0 => ⟨base (2*a), by
    constructor
    · change card (Bits (2*a)) = _
      simp [Bits]
    · change card (Row (2*a)) = _
      simp [Row, width]; omega⟩
  | k+1 => by
    let V := familyAux a k
    refine ⟨step V.val _ (code V.property.1), ?_, ?_⟩
    · convert alph_step V.property.1 using 2
      rfl
    · change card ((V.val.I × V.val.I) × Row _) = _
      simp [Row, V.property.2, width, sq, two_mul]

def family (a k : ℕ) : Words := (familyAux a k).val

theorem alphabet (a k : ℕ) : card (family a k).A = 2^(2*a+2*k) :=
  (familyAux a k).property.1
theorem rows (a k : ℕ) : card (family a k).I = width a k :=
  (familyAux a k).property.2

namespace Words
abbrev Party (W : Words) := W.I × W.A

theorem party_count (a k : ℕ) : card (family a k).Party = width a k * 2^(2*a+2*k) := by
  unfold Party; rw [ Fintype.card_prod, rows, alphabet]

def word (W : Words) (s : W.Seed) : Finset W.Party :=
  Finset.univ.image fun i => (i,W.get s i)

theorem word_card (W : Words) (s : W.Seed) : (W.word s).card = card W.I := by
  rw [word, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h),
    Finset.card_univ]

theorem intersect (W : Words) (s t : W.Seed) :
    ∃ p, p ∈ W.word s ∧ p ∈ W.word t := by
  obtain ⟨i,h⟩ := W.meet s t
  exact ⟨(i,W.get s i), Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl h.symm⟩⟩

end Words

structure Access (P : Type) where
  auth : Finset P → Prop
  upwards : Monotone auth
  nonempty : ∃ A, auth A
  proper : ¬ auth ∅

namespace Words
variable {P : Type} (W : Words) (e : W.Party ↪ P)

def access : Access P where
  auth A := ∃ s, (W.word s).map e ⊆ A
  upwards := by
    rintro A B h ⟨s,hs⟩
    exact ⟨s,hs.trans h⟩
  nonempty := by
    obtain ⟨s⟩ := W.ns
    exact ⟨_,s,Finset.Subset.refl _⟩
  proper := by
    rintro ⟨s,h⟩
    obtain ⟨p,hp,_⟩ := W.intersect s s
    exact Finset.notMem_empty _ (h (Finset.mem_map.mpr ⟨p,hp,rfl⟩))

theorem authorized (s : W.Seed) : (W.access e).auth ((W.word s).map e) :=
  ⟨s,Finset.Subset.refl _⟩

theorem unauthorized (s : W.Seed) :
    ¬ (W.access e).auth ((W.word s)ᶜ.map e) := by
  rintro ⟨t,h⟩
  obtain ⟨p,hp,hq⟩ := W.intersect t s
  exact Finset.mem_compl.mp (Finset.mem_map' e |>.mp
    (h (Finset.mem_map.mpr ⟨p,hp,rfl⟩))) hq

theorem minimal (s : W.Seed) {A} (h : (W.access e).auth A)
    (hs : A ⊆ (W.word s).map e) : A = (W.word s).map e := by
  obtain ⟨t,ht⟩ := h
  apply Finset.eq_of_subset_of_card_le hs
  convert Finset.card_le_card ht using 1
  simp only [Finset.card_map, word_card]

end Words
end Secrets
