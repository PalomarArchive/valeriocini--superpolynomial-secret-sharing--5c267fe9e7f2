module

public import Words.History

@[expose] public section

/-! The concrete dealer and observations for a single recursion step. -/
noncomputable section
namespace Secrets.Trial
open Finset Block Shannon
open scoped Classical

variable {W : Words} {l : ℕ} {Ω : Type}

instance letterNonempty (W : Words) : Nonempty W.A := by
  obtain ⟨q⟩ := W.ns
  obtain ⟨i,_⟩ := W.meet q q
  exact ⟨W.get q i⟩

abbrev State (W : Words) (l : ℕ) (Ω : Type) := Draw W l × Ω
abbrev length (W : Words) (l : ℕ) := Fintype.card W.I ^ 2 * (2*l+1)

structure Game (W : Words) (l : ℕ) (Ω : Type) where
  e : Bits l ≃ Slot W.A
  p : Ω → ℝ
  hp : ∀ i, 0 < p i
  s : Finset Ω
  hs : s.Nonempty
  X : Party W l → Obs Ω
  J : Obs Ω
  S : Obs Ω
  d : ℝ
  hd : 0 ≤ d
  budget : (finite hp s).Budget X J d

namespace Game
variable (g : Game W l Ω)

def E := finite g.hp g.s
def h := g.E.C g.S g.J
def η := (↑(length W l + 2*l : ℕ) : ℝ) * g.d / Fintype.card W.A

def shares (u : Draw W l → Finset (Party W l)) : Obs (State W l Ω) :=
  ask (joinOn g.X) u

def P (n : ℕ) : Obs (State W l Ω) :=
  coin (history n) ⊔ (g.shares (published g.e n) ⊔ lift g.J)

def K (i : W.Party) : Obs (State W l Ω) :=
  coin (history (rank W i.1)) ⊔ (coin (view g.e i) ⊔ (g.shares (known g.e i) ⊔ lift g.J))

def Y (i j : W.Party) : Obs (State W l Ω) :=
  ask g.X (fun c => index i.1 (view g.e i c) j)

def In (i : W.Party) := vec (g.Y i) ⊔ g.K i

def side (n k : ℕ) : Obs (State W l Ω) :=
  coin outer ⊔ (g.P n ⊔ g.shares (later g.e k))

def query (n k : ℕ) : Query (State W l Ω) W.Party where
  side := g.side n k
  use x := earlier n x.1

def stage (n : ℕ) := g.query n n
def T (i : W.Party) := g.query (rank W i.1) (rank W i.1+1)

def D : Dealer (State W l Ω) W.Party where
  s := univ ×ˢ g.s
  p := weight _ g.p
  hp := pos _ g.hp
  full := ⊤
  input := g.In
  reads _ := le_top

def evt (i : W.Party) := g.D.s.filter fun x => letter i.1 x.1 = i.2

def b : Instructions W g.D where
  S := lift g.S
  K := g.K
  Y := g.Y
  T := g.T
  event := g.evt
  rank i := rank W i.1
  earlier _ _ _ h := ((inSet ..).mp h).1
  input_eq _ := rfl
  valid _ := filter_subset ..
  side _ := le_top

def chosen (i : W.Party) (l : ℕ) :=
  setOfF fun c : Draw W l => letter i.1 c = i.2

lemma evt_eq (i : W.Party) : g.evt i = chosen i l ×ˢ g.s := by
  ext ⟨c,x⟩
  simp [evt,D,chosen,and_comm]

lemma dev (i : W.Party) (x : State W l Ω) :
    x ∈ g.b.event i ↔ x.2 ∈ g.s ∧ letter i.1 x.1 = i.2 := by
  change x ∈ g.evt i ↔ _
  rw [g.evt_eq]
  simp [chosen,and_comm]

lemma dne : g.D.s.Nonempty :=
  by
    obtain ⟨c⟩ := (inferInstance : Nonempty (Draw W l))
    exact ⟨(c,g.hs.choose),mem_product.mpr ⟨mem_univ _,g.hs.choose_spec⟩⟩

lemma size (i : W.Party) :
    g.b.size i = ((chosen i l).card:ℝ) / Fintype.card (Draw W l) := by
  change (∑ x ∈ g.evt i, weight (Draw W l) g.p x) /
    (∑ x ∈ (univ : Finset (Draw W l)) ×ˢ g.s, weight _ g.p x) = _
  rw [g.evt_eq,proportion g.hp _ g.hs]

lemma regP (n : ℕ) : Regular (g.P n) :=
  (reg_coin _).sup ((reg_ask _ _).sup (reg_lift _))
lemma regK (i : W.Party) : Regular (g.K i) :=
  (reg_coin _).sup ((reg_coin _).sup ((reg_ask _ _).sup (reg_lift _)))

lemma same_shares (u : Draw W l → Finset (Party W l)) (x y : State W l Ω) :
    same (g.shares u) x y ↔
    u x.1 = u y.1 ∧ ∀ j ∈ u x.1, same (g.X j) x.2 y.2 := by
  rw [shares,same_ask,same_join]

lemma same_P (n : ℕ) (x y : State W l Ω) :
    same (g.P n) x y ↔ history n x.1 = history n y.1 ∧
      (∀ j ∈ published g.e n x.1, same (g.X j) x.2 y.2) ∧ same g.J x.2 y.2 := by
  rw [P,same_sup,same_coin,same_sup,same_shares,same_lift]
  exact and_congr_right (fun h => and_congr (and_iff_right (pub_eq _ h)) Iff.rfl)

lemma same_K (i : W.Party) (x y : State W l Ω) :
    same (g.K i) x y ↔ history (rank W i.1) x.1 = history (rank W i.1) y.1 ∧
      view g.e i x.1 = view g.e i y.1 ∧
      (∀ j ∈ known g.e i x.1, same (g.X j) x.2 y.2) ∧ same g.J x.2 y.2 := by
  rw [K,same_sup,same_coin,same_sup,same_coin,same_sup,same_shares,same_lift]
  refine and_congr_right fun h => and_congr_right fun v => ?_
  exact and_congr (and_iff_right (known_eq _ h v)) Iff.rfl

lemma same_Y (i j : W.Party) {x y : State W l Ω}
    (h : view g.e i x.1 = view g.e i y.1) :
    same (g.Y i j) x y ↔ same (g.X (index i.1 (view g.e i x.1) j)) x.2 y.2 := by
  rw [Y,same_ask]
  exact and_iff_right (by rw [h])

lemma same_side (n k : ℕ) (x y : State W l Ω) :
    same (g.side n k) x y ↔ outer x.1 = outer y.1 ∧ same (g.P n) x y ∧
      (later g.e k x.1 = later g.e k y.1 ∧
        ∀ j ∈ later g.e k x.1, same (g.X j) x.2 y.2) := by
  rw [side,same_sup,same_coin,same_sup,same_shares]

lemma fixK (i : W.Party) (c : Draw W l) :
    atCoin c (g.K i) = joinOn g.X (known g.e i c) ⊔ g.J := by
  simp only [K,shares,fix_sup,fix_coin,fix_lift,fix_ask,bot_sup_eq]

lemma fixY (i j : W.Party) (c : Draw W l) :
    atCoin c (g.Y i j) = g.X (index i.1 (view g.e i c) j) := fix_ask .. 

lemma fixP (n : ℕ) (c : Draw W l) :
    atCoin c (g.P n) = joinOn g.X (published g.e n c) ⊔ g.J := by
  simp only [P,shares,fix_sup,fix_coin,fix_lift,fix_ask,bot_sup_eq]

lemma fixSide (n k : ℕ) (c : Draw W l) :
    atCoin c (g.side n k) = (joinOn g.X (published g.e n c) ⊔ g.J) ⊔
      joinOn g.X (later g.e k c) := by
  simp only [side,shares,fix_sup,fix_coin,fix_ask,fixP,bot_sup_eq]

lemma bound (i : W.Party) :
    (finite g.D.hp (g.b.event i)).C g.b.S (g.b.K i) ≤ g.b.size i*g.h := by
  change (finite (pos _ g.hp) (g.evt i)).C (lift g.S) (g.K i) ≤ _
  rw [g.evt_eq,conditional g.hp _ _ (reg_lift _) (g.regK i) (by intro c d x _; exact same_self ..),
    g.size,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun c _ => by rw [fixK,fix_lift]; exact g.E.C_anti _ le_sup_right

lemma secret (n : ℕ) : (finite g.D.hp g.D.s).C g.b.S (g.P n) ≤ g.h := by
  change (finite (pos _ g.hp) (univ ×ˢ g.s)).C (lift g.S) (g.P n) ≤ _
  rw [conditional g.hp _ _ (reg_lift _) (g.regP n) (by intro c d x _; exact same_self ..)]
  apply le_trans _ (avg_const (ι := Draw W l) g.h).le
  apply avg_mono
  intro c
  rw [fix_lift,g.fixP]
  exact g.E.C_anti _ le_sup_right

end Game
end Secrets.Trial
