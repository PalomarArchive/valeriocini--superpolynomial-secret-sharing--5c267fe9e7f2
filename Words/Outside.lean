module

public import Words.Dealer

@[expose] public section

/-! The additional shares in the query come from later words and the
single unpublished data position of each earlier selected block. -/
noncomputable section
namespace Secrets.Trial
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} (e : Bits l ≃ Slot W.A)

def prior (n : ℕ) (c : Draw W l) :=
  setOfF fun x : Party W l =>
    let i := x.1.1.1
    let j := x.1.1.2
    rank W i < n ∧ x.1.2 = .inr () ∧ x.2 = (raw i c j).1 (t (letter i c))

def outside (n : ℕ) (c : Draw W l) := prior n c ∪ later e (n+1) c

lemma outside_size (n : ℕ) (c : Draw W l) : (outside e n c).card ≤ length W l := by
  have hc : (univ : Finset ((W.I × W.I) × Row l)).card = length W l := by
    simp [length,Row,sq,two_mul]
  rw [← hc]
  apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
  rintro ⟨x,a⟩ ha ⟨y,b⟩ hb (h : x = y)
  subst y
  simp only [mem_coe,outside,mem_union,prior,later,inSet] at ha hb
  rcases ha with ⟨h,_,rfl⟩|⟨h,rfl⟩ <;> rcases hb with ⟨h',_,rfl⟩|⟨h',rfl⟩ <;>
    first | rfl | omega

lemma outside_other {n : ℕ} {c : Draw W l} {x : Party W l} (hx : x ∈ outside e n c) :
    rank W x.1.1.1 ≠ n := by
  rcases mem_union.mp hx with h|h
  · exact ((inSet ..).mp h).1.ne
  · exact (Nat.ne_of_lt ((inSet ..).mp h).1).symm

lemma outside_pub (n : ℕ) (c : Draw W l) : Disjoint (outside e n c) (published e n c) := by
  apply disjoint_left.mpr
  rintro ⟨⟨⟨i,j⟩,k⟩,d⟩ hx hy
  simp only [published,inSet] at hy
  rcases mem_union.mp hx with h|h
  · simp only [prior,inSet] at h
    obtain ⟨_,rfl,rfl⟩ := h
    rcases hy.2 with ⟨b,_,h⟩|⟨b,_,h⟩
    · have h' := (raw i c j).1.injective h
      simp [t,u] at h'
    · have h' := (raw i c j).1.injective h
      simp [t,z] at h'
  · exact (Nat.not_le_of_lt hy.1) (le_trans (Nat.le_succ _) ((inSet ..).mp h).1)

lemma Other.out {i : W.I} {c d : Draw W l} (h : Other i c d) :
    outside e (rank W i) c = outside e (rank W i) d := by
  rw [outside,outside,h.future e]
  apply congrArg (· ∪ later e (rank W i+1) d)
  ext x
  simp only [prior,inSet]
  apply and_congr_right
  intro hi
  have he : raw x.1.1.1 c = raw x.1.1.1 d :=
    congrArg Prod.snd (h.rows _ (fun he => hi.ne (congrArg (rank W) he)))
  rw [he,letters h.outer]

lemma past_index {n : ℕ} (c : Draw W l) (p : W.Party) (hp : p ∈ earlier n c)
    (b : W.Party) :
    index p.1 (view e p c) b ∈ outside e n c ∪ published e n c := by
  obtain ⟨hr,ha⟩ := (inSet ..).mp hp
  by_cases hb : b ∈ W.word (anti p.1 c)
  · apply mem_union_left
    apply mem_union_left
    apply (inSet ..).mpr
    refine ⟨hr,rfl,?_⟩
    simp only [index,zPos,view,data_eq,data,mark,(graph W _ b).mp hb,if_true,ha]
  · exact mem_union_right _ (pub_mono e _ hr (missing e p c b hb))

end Secrets.Trial
