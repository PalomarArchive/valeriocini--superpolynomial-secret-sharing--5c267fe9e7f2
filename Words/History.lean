module

public import Words.Positions

@[expose] public section

noncomputable section
namespace Secrets.Trial
open Finset Block
open scoped Classical
variable {W : Words} {l : ℕ}

def history (n : ℕ) (c : Draw W l) :=
  fun i : {i : W.I // rank W i < n} => rowCoins i.1 c

lemma hist_iff {n} {c d : Draw W l} :
    history n c = history n d ↔ ∀ i, rank W i < n → rowCoins i c = rowCoins i d :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext (fun i => h i i.2)⟩

lemma hist_mono {n m} {c d : Draw W l} (h : history n c = history n d) (hm : m ≤ n) :
    history m c = history m d :=
  hist_iff.mpr fun i hi => hist_iff.mp h i (lt_of_lt_of_le hi hm)

lemma letters {c d : Draw W l} (h : outer c = outer d) (i : W.I) :
    letter i c = letter i d := congrArg (fun q => W.get q i) h

lemma ear_eq {c d : Draw W l} (h : outer c = outer d) (n) : earlier n c = earlier n d := by
  ext p
  simp only [earlier,inSet,letters h]

lemma ear_step (p : W.Party) (c : Draw W l) (h : letter p.1 c = p.2) :
    earlier (rank W p.1 + 1) c = insert p (earlier (rank W p.1) c) := by
  ext j
  simp only [earlier,inSet,mem_insert]
  constructor
  · rintro ⟨hj,hj'⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with he|hl
    · have h1 := rank_inj W he
      exact Or.inl (Prod.ext h1 (by rw [hj',h1,h]))
    · exact Or.inr ⟨hl,hj'⟩
  · rintro (rfl|⟨hl,hj⟩)
    · exact ⟨Nat.lt_succ_self _,h.symm⟩
    · exact ⟨Nat.lt_succ_of_lt hl,hj⟩

variable (e : Bits l ≃ Slot W.A)

lemma view_eq {p : W.Party} {c d : Draw W l} (h : rowCoins p.1 c = rowCoins p.1 d) :
    view e p c = view e p d := by
  have ha : anti p.1 c = anti p.1 d := congrArg Prod.fst h
  have hr : raw p.1 c = raw p.1 d := congrArg Prod.snd h
  funext j
  unfold view; rw [ha,hr]

lemma pub_eq {n} {c d : Draw W l} (h : history n c = history n d) :
    published e n c = published e n d := by
  ext x
  simp only [published,inSet]
  apply and_congr_right
  intro hi
  have hr := hist_iff.mp h _ hi
  have ha : anti x.1.1.1 c = anti x.1.1.1 d := congrArg Prod.fst hr
  have hb : raw x.1.1.1 c = raw x.1.1.1 d := congrArg Prod.snd hr
  rw [ha,hb]

lemma known_eq {p : W.Party} {c d : Draw W l}
    (h : history (rank W p.1) c = history (rank W p.1) d) (hv : view e p c = view e p d) :
    known e p c = known e p d := by rw [known,known,pub_eq e h,hv]

def coded (a b : W.A) (y : Coins W.A l) :=
  block (tag a) (tag b) e y.2.1 (mask (e.symm (y.1 (u b))) y.2.1)

lemma label_eq (p : W.Party) (c : Draw W l) (h : letter p.1 c = p.2) (j : W.I) (k : Row l) :
    (step W l e).get (plusWord e c) ((p.1,j),k) =
    coded e p.2 (W.get (inner p.1 c) j) (view e p c j) k := by
  unfold coded view
  rw [data_eq,← h]
  rfl

lemma plus_same (i : W.I) {c d : Draw W l} (h : outer c = outer d)
    (hu : inner i c = inner i d) (hr : rowCoins i c = rowCoins i d) (j : W.I) (k : Row l) :
    (step W l e).get (plusWord e c) ((i,j),k) =
    (step W l e).get (plusWord e d) ((i,j),k) := by
  let p : W.Party := (i,letter i c)
  rw [label_eq e p c rfl,label_eq e p d (letters h i).symm]
  rw [view_eq e (p := p) hr,show inner p.1 c = inner p.1 d from hu]

lemma later_eq {n} {c d : Draw W l} (h : outer c = outer d)
    (he : ∀ i, n ≤ rank W i → inner i c = inner i d ∧ rowCoins i c = rowCoins i d) :
    later e n c = later e n d := by
  ext ⟨⟨⟨i,j⟩,k⟩,y⟩
  simp only [later,inSet]
  apply and_congr_right
  intro hi
  rw [plus_same e i h (he i hi).1 (he i hi).2]

lemma reveal_eq (p : W.Party) {c d : Draw W l}
    (hc : letter p.1 c = p.2) (hd : letter p.1 d = p.2)
    (hv : view e p c = view e p d) (hq : inner p.1 c = inner p.1 d)
    (hl : later e (rank W p.1+1) c = later e (rank W p.1+1) d) :
    later e (rank W p.1) c = later e (rank W p.1) d := by
  ext ⟨⟨⟨i,j⟩,k⟩,y⟩
  by_cases hi : i = p.1
  · subst i
    simp only [later,inSet,label_eq e p c hc,label_eq e p d hd,hv,hq]
  · have hn := (rank_inj W).ne hi
    have hh := Finset.ext_iff.mp hl (((i,j),k),y)
    simp only [later,inSet] at hh ⊢
    rw [show rank W p.1 ≤ rank W i ↔ rank W p.1 + 1 ≤ rank W i by omega]
    exact hh

lemma later_mono {n m : ℕ} (c : Draw W l) (h : n ≤ m) : later e m c ⊆ later e n c :=
  fun _ hx => (inSet ..).mpr ⟨h.trans ((inSet ..).mp hx).1,((inSet ..).mp hx).2⟩

lemma cover (p : W.Party) (c : Draw W l) (hc : letter p.1 c = p.2)
    (x : Party W l) (hx : x ∈ later e (rank W p.1) c) :
    x ∈ later e (rank W p.1+1) c ∨ x ∈ known e p c ∨
    ∃ b ∈ W.word (inner p.1 c), x = index p.1 (view e p c) b := by
  obtain ⟨⟨⟨i,j⟩,k⟩,y⟩ := x
  simp only [later,inSet] at hx
  rcases hx with ⟨hi,rfl⟩
  rcases hi.eq_or_lt with h|h
  · have hi := rank_inj W h.symm
    subst i
    rcases plus_cover e p c hc j k with h1|h1
    · exact .inr (.inl (mem_union_right _ h1))
    · exact .inr (.inr ⟨_,(graph W _ (j,W.get (inner p.1 c) j)).mpr rfl,h1⟩)
  · exact .inl ((inSet ..).mpr ⟨h,rfl⟩)

structure Other (i : W.I) (c d : Draw W l) : Prop where
  outer : Trial.outer c = Trial.outer d
  rows : ∀ j, j ≠ i → rowCoins j c = rowCoins j d
  qs : ∀ j, j ≠ i → inner j c = inner j d

lemma Other.prev {i : W.I} {c d : Draw W l} (h : Other i c d) :
    history (rank W i) c = history (rank W i) d :=
  hist_iff.mpr fun j hj => h.rows j (fun h => hj.ne (congrArg (rank W) h))

lemma Other.future {i : W.I} {c d : Draw W l} (h : Other i c d) :
    later e (rank W i+1) c = later e (rank W i+1) d := by
  apply later_eq e h.outer
  intro j hj
  have hn : j ≠ i := fun h => by subst j; omega
  exact ⟨h.qs j hn,h.rows j hn⟩

lemma otherQ (i : W.I) (σ : Equiv.Perm W.Seed) (c : Draw W l) : Other i c (rotateQ i σ c) :=
  ⟨rfl,fun _ _ => rfl,fun j h => by simp [rotateQ,inner,rotate,h]⟩

lemma otherV (p : W.Party) (σ : Equiv.Perm W.Seed) (c : Draw W l) :
    Other p.1 c (rotateV e p σ c) := by
  refine ⟨rfl,?_,fun _ _ => rfl⟩
  intro j hj
  change rowCoins j c = rowCoins j (switch e p σ c)
  unfold rowCoins
  apply Prod.ext
  · simp [anti,switch,rotate,hj]
  · funext k; simp [raw,switch,hj]

end Secrets.Trial
