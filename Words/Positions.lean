module

public import Words.Draw

@[expose] public section

noncomputable section
namespace Secrets.Trial
open Finset Block
open scoped Classical

variable {W : Words} {l : ℕ} {α : Type}

def setOfF {β : Type} [Fintype β] (p : β → Prop) : Finset β := univ.filter p
@[simp] lemma inSet {β : Type} [Fintype β] (p : β → Prop) (x : β) :
    x ∈ setOfF p ↔ p x := by simp [setOfF]

lemma graph (W : Words) (q : W.Seed) (p : W.Party) :
    p ∈ W.word q ↔ p.2 = W.get q p.1 := by
  rcases p with ⟨i,a⟩
  rw [Base.memWord]
  simp [eq_comm]

def num [Fintype α] (x : α) := (Fintype.equivFin α x).val
def reserves [Fintype α] (x : α) := setOfF fun k : α => num k < num x

def priv [Fintype α] (e : Bits l ≃ Slot α) (a : α) (y : Coins α l)
    (k : Row l) (d : Slot α) : Prop :=
  match k with
  | .inl (.inl r) => d = tag a (y.2.1 r)
  | .inl (.inr r) => ∃ b, d = tag b (mask (e.symm (y.1 (u b))) y.2.1 r)
  | .inr _ => ∃ b ∈ reserves y.2.2, d = y.1 (z b)

lemma priv_eq [Fintype α] (e : Bits l ≃ Slot α) (a v : α) (x : Coins α l) (k : Row l)
    (d : Slot α) : priv e a (reindex e a v x) k d ↔
      privateView e x.1 x.2.1 v a (reserves x.2.2) k d := by
  rcases k with (j|j)|j
  · rfl
  · simp only [priv,data_eq]; rfl
  · simp only [priv,reserve_eq]; rfl

variable (e : Bits l ≃ Slot W.A)

def zPos (ij : W.I × W.I) (d : Slot W.A) : Party W l := ((ij,.inr ()),d)
def index (i : W.I) (y : Table W l) (p : W.Party) : Party W l :=
  zPos (i,p.1) ((y p.1).1 (u p.2))

lemma index_inj (i : W.I) (y : Table W l) : Function.Injective (index i y) := by
  rintro ⟨j,b⟩ ⟨k,d⟩ h
  simp only [index,zPos,Prod.mk.injEq] at h
  obtain ⟨⟨⟨_,rfl⟩,_⟩,h⟩ := h
  exact Prod.ext rfl (congrArg Prod.fst ((y j).1.injective h))

def privateSet (p : W.Party) (y : Table W l) :=
  setOfF fun x : Party W l => x.1.1.1 = p.1 ∧ priv e p.2 (y x.1.1.2) x.1.2 x.2

def published (n : ℕ) (c : Draw W l) :=
  setOfF fun x : Party W l =>
    let i := x.1.1.1
    let j := x.1.1.2
    let y := raw i c j
    rank W i < n ∧ rowView e y.1 y.2.1 (W.get (anti i c) j) (reserves y.2.2) x.1.2 x.2

def later (n : ℕ) (c : Draw W l) : Finset (Party W l) :=
  setOfF fun x : Party W l =>
    n ≤ rank W x.1.1.1 ∧ x.2 = (step W l e).get (plusWord e c) x.1

def earlier (n : ℕ) (c : Draw W l) :=
  setOfF fun p : W.Party => rank W p.1 < n ∧ p.2 = letter p.1 c

def minusSet (q : W.Seed) (c : Draw W l) : Finset (Party W l) :=
  ((step W l e).word (minusWord e q c))ᶜ

lemma minus_mem (q : W.Seed) (c : Draw W l) (x : Party W l) :
    x ∈ minusSet e q c ↔ x.2 ≠ (step W l e).get (minusWord e q c) x.1 :=
  mem_compl.trans (not_congr (graph _ _ _))

lemma later_zero (c : Draw W l) : later e 0 c = (step W l e).word (plusWord e c) := by
  ext x
  exact (inSet _ _).trans ((and_iff_right (Nat.zero_le _)).trans (graph (step W l e) (plusWord e c) x).symm)

lemma later_end (c : Draw W l) : later e (Fintype.card W.I) c = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  exact (lt_width W _).not_ge ((inSet ..).mp hx).1

lemma earlier_end (W : Words) (c : Draw W l) :
    earlier (Fintype.card W.I) c = W.word (outer c) := by
  ext x
  exact (inSet _ _).trans ((and_iff_right (lt_width W x.1)).trans (graph W (outer c) x).symm)

def known (p : W.Party) (c : Draw W l) :=
  published e (rank W p.1) c ∪ privateSet e p (view e p c)

lemma private_in (p : W.Party) (c : Draw W l) :
    privateSet e p (view e p c) ⊆ published e (rank W p.1 + 1) c := by
  rintro ⟨⟨⟨i,j⟩,k⟩,d⟩ h
  simp only [privateSet,inSet,view] at h
  obtain ⟨rfl,h⟩ := h
  apply (inSet ..).mpr
  exact ⟨Nat.lt_succ_self _,private_public _ _ _ _ _ _ _ _ ((priv_eq ..).mp h)⟩

lemma pub_mono (c : Draw W l) {n m : ℕ} (h : n ≤ m) : published e n c ⊆ published e m c :=
  fun _ hx => (inSet ..).mpr ⟨lt_of_lt_of_le ((inSet ..).mp hx).1 h,((inSet ..).mp hx).2⟩

lemma known_in (p : W.Party) (c : Draw W l) : known e p c ⊆ published e (rank W p.1+1) c :=
  union_subset (pub_mono e _ (Nat.le_succ _)) (private_in e p c)

lemma index_out (p : W.Party) (c : Draw W l) (b : W.Party) :
    index p.1 (view e p c) b ∉ known e p c := by
  intro hx
  rcases mem_union.mp hx with h|h
  · exact (lt_irrefl _) ((inSet ..).mp h).1
  · have hh := ((inSet ..).mp h).2
    change priv e p.2 (view e p c b.1) (.inr ()) ((view e p c b.1).1 (u b.2)) at hh
    unfold view at hh
    rw [data_eq,priv_eq] at hh
    exact hidden_data _ _ _ _ _ _ _ hh

lemma missing (p : W.Party) (c : Draw W l) (b : W.Party)
    (h : b ∉ W.word (anti p.1 c)) :
    index p.1 (view e p c) b ∈ published e (rank W p.1 + 1) c := by
  have hn := mt (graph W _ b).mpr h
  apply (inSet ..).mpr
  refine ⟨Nat.lt_succ_self _,?_⟩
  simp only [index,view,zPos,data_eq]
  exact all_but_one _ _ _ _ _ _ _ hn

lemma pub_minus (q : W.Seed) (c : Draw W l) (n) : published e n c ⊆ minusSet e q c := by
  rintro ⟨⟨⟨i,j⟩,k⟩,d⟩ h
  rw [minus_mem]
  intro eq
  have h' := ((inSet ..).mp h).2
  change d = minus e (raw i c j).1 (raw i c j).2.1 (W.get (anti i c) j) (W.get q i) k at eq
  subst d
  exact public_visible _ _ _ _ _ _ _ h'

lemma unchosen (q : W.Seed) (p : W.Party) (h : p ∉ W.word q) (c : Draw W l) (b : W.Party) :
    index p.1 (view e p c) b ∈ minusSet e q c := by
  rw [minus_mem]
  simp only [index,zPos,view,data_eq]
  exact unselected_visible e _ _ _ _ _ (mt (graph W q p).mpr h)

lemma plus_cover (p : W.Party) (c : Draw W l) (hp : letter p.1 c = p.2) (j : W.I) (k : Row l) :
    let x := (((p.1,j),k),(step W l e).get (plusWord e c) ((p.1,j),k))
    x ∈ privateSet e p (view e p c) ∨ x = index p.1 (view e p c) (j,W.get (inner p.1 c) j) := by
  let y := raw p.1 c j
  let v := W.get (anti p.1 c) j
  let b := W.get (inner p.1 c) j
  have he : (step W l e).get (plusWord e c) ((p.1,j),k) =
      plus e y.1 y.2.1 v p.2 b k := by
    change plus e y.1 y.2.1 v (letter p.1 c) b k = _
    rw [hp]
  dsimp only
  rw [he]
  rcases plus_visible e y.1 y.2.1 v p.2 b (reserves y.2.2) k with h|⟨hk,h⟩
  · exact Or.inl ((inSet ..).mpr ⟨rfl,(priv_eq e p.2 v y k _).mpr h⟩)
  · apply Or.inr
    rw [h,hk]
    simp only [index,view,zPos,data_eq]
    rfl

end Secrets.Trial
