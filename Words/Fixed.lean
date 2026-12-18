module

public import Words.Marked
public import Words.Conditional

@[expose] public section

noncomputable section
namespace Secrets.Trial
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} (e : Bits l ≃ Slot W.A)

def extra (i j : W.Party) (c : Draw W l) :=
  outside e (rank W i.1) c ∪ both i j l

lemma extra_size (i j : W.Party) (c : Draw W l) :
    (extra e i j c).card ≤ length W l + 2*l :=
  (card_union_le ..).trans (Nat.add_le_add (outside_size ..) (both_size ..))

lemma extra_z (i j : W.Party) (c : Draw W l) (d : Slot W.A) :
    zPos (i.1,j.1) d ∉ extra e i j c := by
  intro h
  rcases mem_union.mp h with h|h
  · exact outside_other e h rfl
  · simp [both,cpos,zPos] at h

def fixedSet (i j : W.Party) (L : Finset W.Party) (c : Draw W l) (r : Bits l) (π : Perm W.A) :=
  L.image (index i.1 (edit (view e i c) j.1 (π,r,j.2))) ∪
  (published e (rank W i.1) c ∪ stableSet e i j (view e i c) π r)

lemma separate (i j : W.Party) (L : Finset W.Party) (c : Draw W l) (r : Bits l) (π : Perm W.A) :
    Disjoint (extra e i j c) (fixedSet e i j L c r π) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases mem_union.mp hx with h|h
  · have hn := outside_other e h
    rcases mem_union.mp hy with h'|h'
    · obtain ⟨b,_,rfl⟩ := mem_image.mp h'
      exact hn rfl
    · rcases mem_union.mp h' with h'|h'
      · exact disjoint_left.mp (outside_pub e _ _) h h'
      · exact hn (congrArg (rank W) ((inSet ..).mp h').1)
  · obtain ⟨⟨q,b⟩,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp hy with h'|h'
    · obtain ⟨a,_,he⟩ := mem_image.mp h'
      simp [index,zPos,cpos] at he
    · rcases mem_union.mp h' with h'|h'
      · exact (lt_irrefl _) ((inSet ..).mp h').1
      · simp only [stableSet,inSet,cpos,if_pos,stablePriv] at h'
        obtain ⟨v,hv,he⟩ := h'.2
        exact hv (congrArg Prod.fst he.symm)

lemma unchanged {α : Type} [Fintype α] (π : Perm α) (a b : α) (h : a ≠ b) (q : ℕ) :
    (π * Equiv.swap (u b) (enumZ b q)) (u a) = π (u a) := by
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (by simp [u,h]) (enum_ne b a q).symm]

lemma stable_eq (i j : W.Party) (v : Table W l) (r : Bits l) (π : Perm W.A) (q : ℕ) :
    stableSet e i j v (π * Equiv.swap (u j.2) (enumZ j.2 q)) r = stableSet e i j v π r := by
  ext ⟨⟨⟨a,b⟩,k⟩,d⟩
  simp only [stableSet,inSet]
  by_cases hb : b = j.1
  · rw [if_pos hb,if_pos hb]
    apply and_congr_right
    intro _
    rcases k with (k|k)|k
    · rfl
    · simp only [stablePriv]
      apply exists_congr
      intro w
      exact and_congr_right fun hw => by rw [unchanged π w j.2 hw]
    · rfl
  · rw [if_neg hb,if_neg hb]

lemma fixed_eq (i j : W.Party) (L : Finset W.Party) (hj : j ∉ L)
    (c : Draw W l) (r : Bits l) (π : Perm W.A) (q : ℕ) :
    fixedSet e i j L c r (π * Equiv.swap (u j.2) (enumZ j.2 q)) = fixedSet e i j L c r π := by
  rw [fixedSet,fixedSet,stable_eq]
  congr 1
  apply image_congr
  intro b hb
  by_cases h : b.1 = j.1
  · have hn : b.2 ≠ j.2 := fun he => hj ((Prod.ext h he : b = j) ▸ hb)
    simp only [index,edit,if_pos h,unchanged π _ _ hn]
  · simp only [index,edit,if_neg h]

namespace Game
variable {e} {Ω : Type} (g : Game W l Ω)

lemma data_split (i j : W.Party) (L : Finset W.Party) (c : Draw W l)
    (π : Perm W.A) (r : Bits l) (a : W.A) :
    g.dataSet i L (redraw g.e i j.1 c (π,r,a)) =
    selected g.e i j π r ∪ ((prefixSet (enumZ j.2) π (num a)).image (zPos (i.1,j.1)) ∪
      fixedSet g.e i j L c r π) := by
  have hp := pub_eq g.e (redraw_other g.e i j.1 c (π,r,a)).prev
  rw [dataSet,known,← hp,redraw_view,split_priv,fixedSet]
  have he : index i.1 (edit (view g.e i c) j.1 (π,r,a)) =
      index i.1 (edit (view g.e i c) j.1 (π,r,j.2)) := by
    funext b
    by_cases h : b.1 = j.1 <;> simp [index,edit,h]
  rw [he]
  ac_rfl

end Game
end Secrets.Trial
