module

public import Words.ClaimFive

@[expose] public section

/-! The concrete recursion step and Theorem 1. -/
noncomputable section
namespace Secrets
open Trial Shannon
open scoped Classical

namespace Trial.Game
variable {W : Words} {l : ℕ} {Ω : Type} (g : Game W l Ω)

lemma size_bound {m : ℝ} (hm : 0 < m) (ha : m^2 ≤ (Fintype.card W.A:ℝ)) :
    g.η ≤ 2*(length W l:ℝ)*g.d/m^2 := by
  obtain ⟨q⟩ := W.ns
  obtain ⟨i,_⟩ := W.meet q q
  have hw : 1 ≤ Fintype.card W.I ^ 2 :=
    one_le_pow₀ (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hl : 2*l ≤ length W l := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hw)
  have ht : (↑(length W l+2*l : ℕ):ℝ) ≤ 2*(length W l:ℝ) := by
    exact_mod_cast (show length W l + 2*l ≤ 2*length W l by omega)
  unfold η
  have hd := g.hd
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hd) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ha)

def layout {m : ℝ} (hm : 0 < m) (ha : m^2 ≤ (Fintype.card W.A:ℝ)) :
    Layout W (gap (step W l g.e) g.E g.S g.X g.J) g.h g.d m (length W l) where
  Ω := State W l Ω
  D := g.D
  b := g.b
  η := g.η
  pos := g.nonneg
  small := g.size_bound hm ha
  a := g.schedule g.prepared
  ep := g.endpoints g.prepared

end Trial.Game

theorem layouts : Layouts := by
  intro a k _ Ω p hp s hs S X J d hd hD
  let g : Game (family a k) (2*a+2*k+2) Ω :=
    ⟨code (W := family a k) (alphabet a k),p,hp,s,hs,X,J,S,d,hd,hD⟩
  have ha : ((2:ℝ)^a)^2 ≤ (Fintype.card (family a k).A:ℝ) := by
    rw [alphabet, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hw : width a (k+1) = length (family a k) (2*a+2*k+2) := by
    rw [width,length,rows]
  rw [hw]
  exact ⟨g.layout (by positivity) ha⟩

theorem lemma_three (a k : ℕ) (ha : 1 ≤ a) : FiniteGap a k := by
  induction k with
  | zero => exact base_case a
  | succ k ih => exact step_of_layouts layouts a k ha ih

/-- The superpolynomial lower bound for perfect secret sharing. -/
theorem theorem_one : Statement := theorem_one_of_layouts layouts

end Secrets
