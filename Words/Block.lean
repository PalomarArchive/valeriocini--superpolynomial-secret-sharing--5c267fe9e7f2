module

public import Words.Base
public import PrefixSwap

@[expose] public section

/-! Section 4. A single block of the coupling. The four families of
positions are explicit. The fourth family is unused. -/
noncomputable section
namespace Secrets
open Finset
open scoped Classical

variable {α β : Type}

lemma avg_comm [Fintype α] [Fintype β] (g : α → β → ℝ) :
    avg (fun a => avg (g a)) = avg (fun b => avg (fun a => g a b)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

lemma perm_uniform [Fintype α] [Nonempty α] [DecidableEq α] (a : α) (g : α → ℝ) :
    avg (fun π : Equiv.Perm α => g (π a)) = avg g := by
  have he (b : α) :
      avg (fun π : Equiv.Perm α => g (π b)) = avg (fun π : Equiv.Perm α => g (π a)) := by
    simpa using avg_equiv (Equiv.mulRight (Equiv.swap a b)) (fun π : Equiv.Perm α => g (π a))
  have h := avg_comm (fun b => fun π : Equiv.Perm α => g (π b))
  simp only [he,avg_const,avg_equiv] at h
  exact h

namespace Block
variable {l : ℕ}

abbrev Slot (α : Type) := α × Bool × Bool
abbrev Perm (α : Type) := Equiv.Perm (Slot α)
def u (b : α) : Slot α := (b,false,false)
def t (a : α) : Slot α := (a,false,true)
def z (b : α) : Slot α := (b,true,false)
def tag (a : α) (b : Bool) : Slot α := (a,b,false)
def mark (v a b : α) : Slot α := if b = v then t a else u b
def data (π : Perm α) (v a b : α) := π (mark v a b)
def r (e : Bits l ≃ Slot α) (π : Perm α) (c : Bits l) (a : α) :=
  mask (e.symm (π (t a))) c
def s (e : Bits l ≃ Slot α) (π : Perm α) (c : Bits l) (v a b : α) :=
  mask (e.symm (data π v a b)) (r e π c a)

variable (e : Bits l ≃ Slot α) (π : Perm α) (c : Bits l) (v a b : α)

lemma mark_inj (v a : α) : Function.Injective (mark v a) := by
  intro b b' h
  unfold mark at h
  split at h <;> split at h <;> simp_all [t,u]

lemma data_inj : Function.Injective (data π v a) := π.injective.comp (mark_inj v a)

lemma fixed_other {a' : α} (ha : a' ≠ a) (b : α) : data π v a' b ≠ π (t a) := by
  apply π.injective.ne
  unfold mark
  split <;> simp [u,t,ha]

lemma data_reserve (x : α) : data π v a b ≠ π (z x) := by
  apply π.injective.ne
  unfold mark
  split <;> simp [u,t,z]

@[simp] lemma same_column : s e π c v a v = c := by
  funext i
  simp [s,data,mark,r,mask]

@[simp] lemma plus_last : e (mask (r e π c a) (s e π c v a b)) = data π v a b := by
  suffices mask (r e π c a) (s e π c v a b) = e.symm (data π v a b) by simp [this]
  funext i
  simp only [mask,s]
  cases r e π c a i <;> cases e.symm (data π v a b) i <;> rfl

@[simp] lemma minus_last : e (mask (flip (r e π c a)) (flip c)) = π (t a) := by
  rw [mask_flip]
  suffices mask (r e π c a) c = e.symm (π (t a)) by simp [this]
  funext i
  simp [r,mask]

def plus := block (tag a) (tag b) e (r e π c a) (s e π c v a b)
def minus := block (tag a) (tag v) e (flip (r e π c a)) (flip c)

def rowView (reserve : Finset α) (i : Row l) (x : Slot α) : Prop :=
  match i with
  | .inl (.inl j) => ∃ a', x = tag a' (r e π c a' j)
  | .inl (.inr j) => ∃ a' b', x = tag b' (s e π c v a' b' j)
  | .inr _ => (∃ b', b' ≠ v ∧ x = π (u b')) ∨ (∃ y ∈ reserve, x = π (z y))

def privateView (reserve : Finset α) (i : Row l) (x : Slot α) : Prop :=
  match i with
  | .inl (.inl j) => x = tag a (r e π c a j)
  | .inl (.inr j) => ∃ b', x = tag b' (s e π c v a b' j)
  | .inr _ => ∃ y ∈ reserve, x = π (z y)

lemma private_public (reserve : Finset α) (i : Row l) (x : Slot α) :
    privateView e π c v a reserve i x → rowView e π c v reserve i x := by
  rcases i with (j|j)|j
  · exact fun h => ⟨a,h⟩
  · exact fun h => ⟨a,h⟩
  · exact Or.inr

lemma hidden_data (reserve : Finset α) :
    ¬privateView e π c v a reserve (.inr ()) (data π v a b) := by
  rintro ⟨y,_,h⟩
  exact data_reserve π v a b y h

lemma plus_visible (reserve : Finset α) (i : Row l) :
    privateView e π c v a reserve i (plus e π c v a b i) ∨
      (i = .inr () ∧ plus e π c v a b i = data π v a b) := by
  rcases i with (j|j)|⟨⟩
  · exact .inl rfl
  · exact .inl ⟨b,rfl⟩
  · exact .inr ⟨rfl,plus_last ..⟩

lemma all_but_one (reserve : Finset α) (hb : b ≠ v) :
    rowView e π c v reserve (.inr ()) (data π v a b) :=
  Or.inl ⟨b,hb,by simp [data,mark,hb]⟩

lemma public_visible (reserve : Finset α) (i : Row l) :
    ¬rowView e π c v reserve i (minus e π c v a i) := by
  rcases i with (j|j)|⟨⟩
  · rintro ⟨a',h⟩
    simp [minus,block,tag,flip] at h
    obtain ⟨rfl,h⟩ := h
    simp at h
  · rintro ⟨a',b',h⟩
    simp [minus,block,tag,flip] at h
    obtain ⟨rfl,h⟩ := h
    simp at h
  · rw [minus,block,minus_last]
    simp [rowView,u,z,t]

lemma unselected_visible {a' : α} (h : a' ≠ a) :
    data π v a' b ≠ minus e π c v a (.inr ()) := by
  rw [minus,block,minus_last]
  exact fixed_other π v a h b

variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
lemma fixed_view (F : Bits l → (α → Slot α) → (α → Slot α) → ℝ) :
    avg (fun π : Perm α => avg (fun c : Bits l =>
      F (r e π c a) (data π v a) (π ∘ z))) =
    avg (fun π : Perm α => avg (fun c : Bits l => F c (π ∘ u) (π ∘ z))) := by
  have he (π : Perm α) :
      avg (fun c : Bits l => F (r e π c a) (data π v a) (π ∘ z)) =
      avg (fun c : Bits l => F c (data π v a) (π ∘ z)) :=
    avg_equiv (Base.xorEquiv (e.symm (π (t a)))) (fun c => F c (data π v a) (π ∘ z))
  simp_rw [he]
  unfold avg
  apply congrArg (· / (Fintype.card (Perm α) : ℝ))
  exact sum_replace_column u (t a) z v (fun _ _ h => congrArg Prod.fst h)
    (by simp [u,t]) (by simp [u,z]) (by simp [z,t])
    (fun d y => (∑ c, F c d y) / (Fintype.card (Bits l) : ℝ))

lemma plus_uniform (F : Bits l → Bits l → ℝ) :
    avg (fun π : Perm α => avg (fun c : Bits l => F (r e π c a) (s e π c v a b))) =
      avg (fun x => avg (F x)) := by
  let G := fun d : Slot α => avg (fun x => F x (mask (e.symm d) x))
  have eq (π : Perm α) :
      avg (fun c : Bits l => F (r e π c a) (s e π c v a b)) = G (π (mark v a b)) :=
    avg_equiv (Base.xorEquiv (e.symm (π (t a)))) (fun x => F x (mask (e.symm (π (mark v a b))) x))
  simp_rw [eq]
  rw [perm_uniform,← avg_equiv e G]
  simp only [G,Equiv.symm_apply_apply]
  rw [avg_comm]
  have hc (x y : Bits l) : mask y x = mask x y := by funext i; simp [mask,Bool.xor_comm]
  congr 1
  funext x
  simp_rw [fun y => hc x y]
  exact avg_equiv (Base.xorEquiv x) (F x)

def flipEquiv (l : ℕ) : Bits l ≃ Bits l where
  toFun := flip
  invFun := flip
  left_inv x := by funext i; simp [flip]
  right_inv x := by funext i; simp [flip]

lemma minus_uniform (F : Bits l → Bits l → ℝ) :
    avg (fun π : Perm α => avg (fun c : Bits l => F (flip (r e π c a)) (flip c))) =
      avg (fun x => avg (F x)) := by
  rw [avg_comm,avg_comm F]
  have eq (c : Bits l) :
      avg (fun π : Perm α => F (flip (r e π c a)) (flip c)) =
        avg (fun x => F x (flip c)) := by
    let G := fun d => F (flip (mask (e.symm d) c)) (flip c)
    change avg (fun π : Perm α => G (π (t a))) = _
    rw [perm_uniform,← avg_equiv e G]
    have hc (x : Bits l) : mask x c = mask c x := by funext i; simp [mask,Bool.xor_comm]
    simp only [G,Equiv.symm_apply_apply,hc]
    exact avg_equiv ((Base.xorEquiv c).trans (flipEquiv l)) (fun x => F x (flip c))
  simp_rw [eq]
  exact avg_equiv (flipEquiv l) (fun y => avg (fun x => F x y))

end Block
end Secrets
