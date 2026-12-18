module

public import Words.Blind

@[expose] public section

noncomputable section
namespace Secrets.Trial.Game
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} {Ω : Type} (g : Game W l Ω)

lemma oldP {n m : ℕ} (hm : m ≤ n) {x y : State W l Ω} (h : same (g.P n) x y) :
    same (g.P m) x y := by
  obtain ⟨hh,hp,hj⟩ := (g.same_P ..).mp h
  exact (g.same_P ..).mpr ⟨hist_mono hh hm,fun j hj => hp _ (pub_mono g.e _ hm hj),hj⟩

lemma hidden_from (i : W.Party) {n : ℕ} (hn : rank W i.1 < n) :
    chooseObs (fun x => anti i.1 x.1) (g.b.hidden i) ≤ g.P n := by
  apply le_obs
  intro x y h
  obtain ⟨hh,hp,hj⟩ := (g.same_P ..).mp (g.oldP (Nat.succ_le_of_lt hn) h)
  have hr := hist_iff.mp hh i.1 (Nat.lt_succ_self _)
  have hv := view_eq g.e (p := i) hr
  rw [same_choose,Instructions.hidden,same_sup,same_join]
  refine ⟨congrArg Prod.fst hr,fun j hj => (g.same_Y i j hv).mpr
    (hp _ (missing g.e i _ j (mem_compl.mp hj))),?_⟩
  exact (g.same_K ..).mpr ⟨hist_mono hh (Nat.le_succ _),hv,fun _ hj => hp _ (known_in _ _ _ hj),hj⟩

def cmp (i : W.Party) (hi : (g.b.event i).Nonempty) :
    g.b.Compare i (g.stage (rank W i.1)) (g.stage (rank W i.1+1)) where
  Q x := inner i.1 x.1
  V x := anti i.1 x.1
  left := g.blindQ i hi
  right := g.blindV i hi
  preUse _ _ := rfl
  postUse x hx := ear_step i x.1 ((g.dev ..).mp hx).2
  pastUse _ h := (lt_irrefl _) ((inSet ..).mp h).1
  reveal := by
    intro x hx y hy h
    rw [same_choose,same_sup,Instructions.seen,same_sup,same_join] at h
    obtain ⟨hq,hs,hb,hk⟩ := h
    obtain ⟨ho,hp,hl,hr⟩ := (g.same_side ..).mp hs
    obtain ⟨_,hv,hk,_⟩ := (g.same_K ..).mp hk
    have hc := ((g.dev ..).mp hx).2
    refine (g.same_side ..).mpr ⟨ho,hp,reveal_eq g.e i hc ((g.dev ..).mp hy).2 hv hq hl,?_⟩
    intro j hj
    rcases cover g.e i x.1 hc j hj with h|h|⟨b,hb',rfl⟩
    · exact hr _ h
    · exact hk _ h
    · exact (g.same_Y _ _ hv).mp (hb b hb')
  recover := by
    intro x _ y _ h
    obtain ⟨ho,hp,hl⟩ := (g.same_side ..).mp h
    rw [same_choose,same_sup]
    have hv : same (chooseObs (fun x => anti i.1 x.1) (g.b.hidden i)) x y :=
      (g.hidden_from i (Nat.lt_succ_self _)) hp
    exact ⟨hv.1,(g.same_side ..).mpr ⟨ho,g.oldP (Nat.le_succ _) hp,hl⟩,hv.2⟩

def finalP := g.P (Fintype.card W.I)

lemma outer_ok (i : W.Party) (hi : (g.b.event i).Nonempty) :
    g.b.Outer i (fun x => letter i.1 x.1) (g.cmp i hi).V g.finalP where
  event := rfl
  independent := indep_sub ((g.symU _).independent g.D.hp)
    (sup_le_sup le_rfl le_sup_right) (obs_le fun _ _ h => letters h _)
  coin := le_top
  all := le_top
  contains := g.hidden_from i (lt_width W _)

end Secrets.Trial.Game
