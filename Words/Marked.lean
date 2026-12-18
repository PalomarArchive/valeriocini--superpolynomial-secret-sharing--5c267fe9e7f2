module

public import Words.Resample

@[expose] public section

/-! Separate the marked column of one block from the observations that
stay fixed when its data position is exchanged with a reserve position. -/
noncomputable section
namespace Secrets.Trial
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} (e : Bits l ≃ Slot W.A)

variable {α : Type} [Fintype α]

def enumZ (b : α) (q : ℕ) : Slot α :=
  z (if h : q < Fintype.card α then (Fintype.equivFin α).symm ⟨q,h⟩ else b)

lemma enum_ne (b d : α) (q : ℕ) : enumZ b q ≠ u d := by simp [enumZ,z,u]
lemma enum_inj (b : α) (m n : ℕ) (hm : m < n) (hn : n < Fintype.card α) :
    enumZ b m ≠ enumZ b n := by
  intro h
  rw [enumZ,enumZ,dif_pos (hm.trans hn),dif_pos hn] at h
  have he : (Fintype.equivFin α).symm ⟨m,hm.trans hn⟩ =
      (Fintype.equivFin α).symm ⟨n,hn⟩ := congrArg Prod.fst h
  exact hm.ne (congrArg Fin.val ((Fintype.equivFin α).symm.injective he))

lemma prefix_mem (b a : α) (π : Perm α) (d : Slot α) :
    d ∈ prefixSet (enumZ b) π (num a) ↔ ∃ k ∈ reserves a, d = π (z k) := by
  rw [prefixSet,mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    have hl := mem_range.mp hn
    have h : n < Fintype.card α := hl.trans (Fintype.equivFin α a).isLt
    refine ⟨(Fintype.equivFin α).symm ⟨n,h⟩,?_,by rw [enumZ,dif_pos h]⟩
    simpa only [reserves,inSet,num,Equiv.apply_symm_apply] using hl
  · rintro ⟨k,hk,rfl⟩
    simp only [reserves,inSet] at hk
    refine ⟨num k,mem_range.mpr hk,?_⟩
    rw [enumZ,dif_pos (show num k < Fintype.card α from (Fintype.equivFin α k).isLt)]
    simp [num]

def cpos (i j : W.Party) (q : Fin l) (v : Bool) : Party W l :=
  (((i.1,j.1),.inl (.inr q)),tag j.2 v)

def both (i j : W.Party) (l : ℕ) : Finset (Party W l) :=
  (univ : Finset (Fin l × Bool)).image fun a => cpos i j a.1 a.2

def selected (i j : W.Party) (π : Perm W.A) (r : Bits l) : Finset (Party W l) :=
  (univ : Finset (Fin l)).image fun q => cpos i j q (mask (e.symm (π (u j.2))) r q)

lemma both_size (i j : W.Party) : (both i j l).card ≤ 2*l := by
  apply card_image_le.trans
  simp [mul_comm]

lemma selected_sub (i j : W.Party) (π : Perm W.A) (r : Bits l) :
    selected e i j π r ⊆ both i j l := by
  intro x hx
  obtain ⟨q,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨(q,_),mem_univ _,rfl⟩

def stablePriv (a b : W.A) (π : Perm W.A) (r : Bits l) (k : Row l) (d : Slot W.A) : Prop :=
  match k with
  | .inl (.inl q) => d = tag a (r q)
  | .inl (.inr q) => ∃ v, v ≠ b ∧ d = tag v (mask (e.symm (π (u v))) r q)
  | .inr _ => False

def stableSet (i j : W.Party) (v : Table W l) (π : Perm W.A) (r : Bits l) :=
  setOfF fun x : Party W l =>
    x.1.1.1 = i.1 ∧
    if x.1.1.2 = j.1 then stablePriv e i.2 j.2 π r x.1.2 x.2
    else priv e i.2 (v x.1.1.2) x.1.2 x.2

lemma split_priv (i j : W.Party) (v : Table W l) (π : Perm W.A) (r : Bits l) (a : W.A) :
    privateSet e i (edit v j.1 (π,r,a)) =
      selected e i j π r ∪ ((prefixSet (enumZ j.2) π (num a)).image (zPos (i.1,j.1)) ∪
        stableSet e i j v π r) := by
  ext ⟨⟨⟨h,b⟩,k⟩,d⟩
  by_cases hh : h = i.1
  · subst h
    by_cases hb : b = j.1
    · subst b
      rcases k with (q|q)|⟨⟩
      · simp [selected,cpos,zPos,stableSet,privateSet,edit,priv,stablePriv,eq_comm]
      · simp [selected,cpos,zPos,stableSet,privateSet,edit,priv,stablePriv]
        constructor
        · rintro ⟨x,hx⟩
          by_cases h : x = j.2
          · subst x; exact Or.inl hx.symm
          · exact Or.inr ⟨x,h,hx⟩
        · rintro (h|⟨x,_,h⟩)
          · exact ⟨_,h.symm⟩
          · exact ⟨_,h⟩
      · simp [selected,cpos,zPos,stableSet,privateSet,edit,priv,stablePriv,prefix_mem]
    · simp [selected,cpos,zPos,stableSet,privateSet,edit,hb,Ne.symm hb]
  · simp [selected,cpos,zPos,stableSet,privateSet,hh,Ne.symm hh]

end Secrets.Trial
