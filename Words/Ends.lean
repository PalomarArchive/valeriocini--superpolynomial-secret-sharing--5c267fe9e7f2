module

public import Words.Compare

@[expose] public section

noncomputable section
namespace Secrets.Trial.Game
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} {Ω : Type} (g : Game W l Ω)

def negView (q : W.Seed) : Obs (State W l Ω) :=
  coin (fun c : Draw W l => c) ⊔ (g.shares (minusSet g.e q) ⊔ lift g.J)

lemma neg_read (q : W.Seed) {x y : State W l Ω} (h : same (g.negView q) x y) :
    x.1 = y.1 ∧ (∀ j ∈ minusSet g.e q x.1, same (g.X j) x.2 y.2) ∧ same g.J x.2 y.2 := by
  rw [negView,same_sup,same_sup,same_shares] at h
  exact ⟨h.1,h.2.1.2,h.2.2⟩

lemma negP (q : W.Seed) : g.finalP ≤ g.negView q := by
  apply le_obs
  intro x y h
  obtain ⟨he,hx,hj⟩ := g.neg_read q h
  exact (g.same_P ..).mpr ⟨by rw [he],fun _ ht => hx _ (pub_minus _ _ _ _ ht),hj⟩

lemma negIn (q : W.Seed) (i : W.Party) (hi : i ∉ W.word q) :
    g.D.input i ≤ g.negView q := by
  apply le_obs
  intro x y h
  obtain ⟨he,hx,hj⟩ := g.neg_read q h
  have hv : view g.e i x.1 = view g.e i y.1 := by rw [he]
  change same (g.In i) x y
  rw [In,same_sup,same_vec,same_K]
  exact ⟨fun b => (g.same_Y i b hv).mpr (hx _ (unchosen g.e q i hi _ b)),
    by rw [he],hv,fun _ ht => hx _ (pub_minus _ _ _ _ (known_in _ _ _ ht)),hj⟩

lemma atStart (c : Draw W l) :
    atCoin c (g.side 0 0) = joinOn g.X ((step W l g.e).word (plusWord g.e c)) ⊔ g.J := by
  have h : published g.e 0 c = ∅ :=
    eq_empty_of_forall_notMem fun _ ht => Nat.not_lt_zero _ ((inSet ..).mp ht).1
  rw [fixSide,h,later_zero,join_empty,bot_sup_eq,sup_comm]

lemma collect {A : Obs (State W l Ω)} (ha : Regular A) :
    (finite g.D.hp g.D.s).C g.b.S A =
    avg fun c => g.E.C g.S (atCoin c A) := by
  exact conditional g.hp univ g.s (reg_lift _) ha (fun _ _ _ _ => same_self ..)

lemma initial :
    gap (step W l g.e) g.E g.S g.X g.J + (finite g.D.hp g.D.s).C g.b.S (g.side 0 0) =
    avg fun q => (finite g.D.hp g.D.s).C g.b.S (g.negView q) := by
  have h₀ : Regular (g.side 0 0) := (reg_coin _).sup ((g.regP _).sup (reg_ask _ _))
  have h₁ (q : W.Seed) : Regular (g.negView q) :=
    (reg_coin _).sup ((reg_ask _ _).sup (reg_lift _))
  unfold gap
  rw [avg_sub,g.collect h₀]
  simp only [g.atStart]
  conv_rhs => arg 1; ext q; rw [g.collect (h₁ q)]
  simp only [negView,fix_sup,fix_coin,shares,fix_ask,bot_sup_eq,fix_lift,minusSet]
  have hp := avg_plus g.e (fun q => g.E.C g.S (joinOn g.X ((step W l g.e).word q) ⊔ g.J))
  have hm := avg_minus g.e (fun q => g.E.C g.S (joinOn g.X ((step W l g.e).word q)ᶜ ⊔ g.J))
  rw [hp,hm]
  erw [sub_add_cancel]
  apply congrArg avg
  funext q
  apply congrArg (g.E.C g.S)
  apply congrArg (· ⊔ g.J)
  apply congrArg (joinOn g.X)
  ext z
  have hh (s : Finset (Party W l)) (a : Party W l) : a ∈ sᶜ ↔ a ∉ s := mem_compl
  exact mem_compl.trans (hh _ _).symm

lemma lastSide :
    g.side (Fintype.card W.I) (Fintype.card W.I) = coin outer ⊔ g.finalP := by
  apply eq_obs
  intro x y
  simp only [same_side,later_end,notMem_empty,false_implies,implies_true,and_true,
    same_sup,same_coin,finalP]

def Prepared := ∀ i, (g.b.event i).Nonempty → g.b.Ready i (g.b.size i*g.d) (g.b.size i*g.η)

def schedule (hr : g.Prepared) : Schedule g.b g.h g.d g.η where
  ord := (order W).symm
  U x := outer x.1
  stage := g.stage
  P := g.finalP
  event _ := rfl
  knows _ j := obs_le fun _ _ h => letters ((g.same_side ..).mp h).1 j
  compare := g.cmp
  outer := g.outer_ok
  bound := g.bound
  ready := hr
  positive := g.dne
  secret := g.secret _
  ini _ := eq_empty_of_forall_notMem fun _ h => Nat.not_lt_zero _ ((inSet ..).mp h).1
  lastUse x := earlier_end W x.1
  lastSide := g.lastSide
  coin := le_top
  all := le_top
  data := le_top
  fair := (g.symU (Fintype.card W.I)).fair g.D.hp g.dne
  independent := (g.symU _).independent g.D.hp

def endpoints (hr : g.Prepared) :
    Endpoints (g.schedule hr) (gap (step W l g.e) g.E g.S g.X g.J) where
  minus := g.negView
  reads _ := le_top
  published := g.negP
  unselected := g.negIn
  initial := g.initial.le

end Secrets.Trial.Game
