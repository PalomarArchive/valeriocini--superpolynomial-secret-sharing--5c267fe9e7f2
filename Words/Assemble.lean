module

public import Words.Schedule

@[expose] public section

/-! Section 5 with no assumed messages. The remaining construction uses
only the dealer, the original shares and the independent block coins. -/
noncomputable section
namespace Secrets
open Finset Shannon
open scoped Classical

structure Endpoints {Ω : Type} {W : Words} {D : Dealer Ω W.Party}
    {b : Instructions W D} {h d η : ℝ} (a : Schedule b h d η) (δ : ℝ) where
  minus : W.Seed → Obs Ω
  reads : ∀ q, minus q ≤ D.full
  published : ∀ q, a.P ≤ minus q
  unselected : ∀ q i, i ∉ W.word q → D.input i ≤ minus q
  initial : δ + (finite D.hp D.s).C b.S (a.stage 0).side ≤
    avg fun q => (finite D.hp D.s).C b.S (minus q)

namespace Schedule
variable {Ω : Type} {W : Words} {D : Dealer Ω W.Party}
    {b : Instructions W D} {m : ℕ} {h d η δ ε B : ℝ}
    (a : Schedule b h d η) (e : Experiment D)

theorem simulate (ep : Endpoints a δ) : δ + score e b.S (a.stage 0) ≤
    test W (finite e.hq e.t) (e.old b.S) e.M (e.old a.P) false := by
  rw [a.start]
  apply ep.initial.trans
  apply avg_mono
  intro q
  have he := e.proj.projected D.hp e.hq b.S (ep.minus q)
  rw [← he]
  change _ ≤ (finite e.hq e.t).C (e.old b.S) (joinOn e.M (W.word q)ᶜ ⊔ e.old a.P)
  exact e.local_all.privacy _ (pull_mono _ (ep.reads q)) (pull_mono _ a.data)
    (pull_mono _ (ep.published q)) (fun i hi => pull_mono _ (ep.unselected q i (mem_compl.mp hi)))

theorem exists_built (r : Fin m) (he : 0 ≤ ε) (hb : 0 < B) (ih : Universal W ε B)
    (a : Schedule b h d η) :
    ∃ e : Experiment D, Built b e m ε B d η :=
  b.generate r he hb ih (fun i => b.size i*d) (fun i => b.size i*η)
    (active b) (fun i hi => a.ready i (mem_filter.mp hi).2)

theorem build (ep : Endpoints a δ) (r : Fin m) (hh : 0 ≤ h) (hη : 0 ≤ η)
    (hb : 0 < B) (ih : Universal W ((Fintype.card W.I : ℝ)^3/m) B)
    (w' : ℝ) (small : η ≤ 2*w'*d/(m:ℝ)^2) :
    Nonempty (Replacement W δ h d m B (Fintype.card W.I) w') := by
  have he : 0 ≤ (Fintype.card W.I:ℝ)^3/m := by positivity
  obtain ⟨e,g⟩ := exists_built r he hb ih a
  exact ⟨{
    Ω := e.State
    p := e.q
    hp := e.hq
    s := e.t
    S := e.old b.S
    P := e.old a.P
    M := e.M
    H := fun n => score e b.S (a.stage n)
    η := η
    nonneg := hη
    small := small
    rows := rfl
    secret := (e.proj.projected D.hp e.hq _ _).trans_le a.secret
    cost := a.budget e g hh hη
    final := a.finish e
    simulation := a.simulate e ep
    row := a.delta e g he }⟩

end Schedule

/-- All objects in this specification precede the conditional sampling.
In particular it does not quantify over an array of messages. -/
structure Layout (W : Words) (δ h d m w' : ℝ) where
  Ω : Type
  D : Dealer Ω W.Party
  b : Instructions W D
  η : ℝ
  pos : 0 ≤ η
  small : η ≤ 2*w'*d/m^2
  a : Schedule b h d η
  ep : Endpoints a δ

def Layouts : Prop :=
  ∀ (a k : ℕ), 1 ≤ a →
  ∀ {Ω : Type} (p : Ω → ℝ) (hp : ∀ i, 0 < p i) (s : Finset Ω), s.Nonempty →
    ∀ (S : Obs Ω) (X : (family a (k+1)).Party → Obs Ω) (J : Obs Ω)
    (d : ℝ), 0 ≤ d → (finite hp s).Budget X J d →
    Nonempty (Layout (family a k) (gap (family a (k+1)) (finite hp s) S X J)
      ((finite hp s).C S J) d (2^a) (width a (k+1)))

theorem step_of_layouts (layout : Layouts) : Step := by
  intro a k ha ih Ω p hp s S X J d hd hD
  by_cases hs : s.Nonempty
  · obtain ⟨l⟩ := layout a k ha p hp s hs S X J d hd hD
    have hm : 0 < (2:ℕ)^a := by positivity
    have hb : 0 < denom a k := by unfold denom; positivity
    have ih' : Universal (family a k) ((Fintype.card (family a k).I : ℝ)^3 / ↑((2:ℕ)^a))
        (denom a k) := by
      rw [rows,Nat.cast_pow,Nat.cast_ofNat]
      exact ih
    obtain ⟨r⟩ := l.a.build l.ep (⟨0,hm⟩ : Fin ((2:ℕ)^a)) (Entropy.C_nonneg ..) l.pos hb ih'
      (width a (k+1)) (by push_cast; exact l.small)
    rw [rows] at ih'
    have hw : (1:ℝ) ≤ width a k := by exact_mod_cast width_pos a k
    have hW : (2:ℝ)*(width a k:ℝ)^2 ≤ width a (k+1) := by
      exact_mod_cast show 2*width a k^2 ≤ width a (k+1) from by
        rw [width,mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    have hm' : (2:ℝ) ≤ 2^a := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha
    have hB : (2:ℝ)^a ≤ denom a k := by
      unfold denom
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2^a by linarith) (show 1 ≤ k+1 by omega)
    rw [rows,Nat.cast_pow,Nat.cast_ofNat] at r
    rw [show denom a (k+1) = 2^a * denom a k by unfold denom; rw [pow_succ' _ (k+1)]]
    exact compose hw hW hm' hB (Entropy.C_nonneg ..) hd ih r
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [gap,avg,finite,Entropy.C,ent]
    unfold factor denom
    positivity

theorem theorem_one_of_layouts (layout : Layouts) : Statement :=
  theorem_one_of_step (step_of_layouts layout)

end Secrets
