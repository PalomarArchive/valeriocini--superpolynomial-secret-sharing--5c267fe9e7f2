module

public import Words.Construction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Section 6, with integer parameters. No subsequence in the final bound. -/

noncomputable section
namespace Secrets
open Filter Real

def depth (L : ℕ) : ℕ := Nat.log 2 L - 2 * (Nat.log 2 (Nat.log 2 L) + 1)
def cost (L : ℕ) : ℕ := (Nat.log 2 L + 2) * 2^(depth L + 1)
def scale (L : ℕ) : ℕ := (L - 2 * depth L - cost L) / 2

lemma sq_le_pow_two (i : ℕ) (h : 4 ≤ i) : i^2 ≤ 2^i := by
  induction i, h using Nat.le_induction with
  | base => decide
  | succ i h ih =>
    rw [pow_succ 2 i]
    nlinarith

lemma width_bound (a k L t : ℕ) (h : 2*a + 2*k ≤ L) (ht : L < 2^(t+1)) :
    width a k ≤ 2^((t+2) * (2^(k+1)-1)) := by
  have fac : 2 * (2*a+2*k) + 1 ≤ 2^(t+2) := by
    rw [show t+2 = t+1+1 by rfl, pow_succ]
    omega
  induction k with
  | zero => simpa [width] using fac
  | succ k ih =>
    have prev := ih (by omega) (by omega)
    rw [width]
    have p : 0 < 2^(k+1) := by positivity
    have e : 2^(k+1+1) - 1 = (2^(k+1)-1)*2 + 1 := by rw [pow_succ 2 (k+1)]; omega
    have ee : (t+2) * (2^(k+1+1)-1) = ((t+2)*(2^(k+1)-1))*2 + (t+2) := by
      rw [e]; ring
    rw [ee, pow_add 2 (_ * 2) (t+2), pow_mul 2 _ 2]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left prev 2) ?_
    rw [show 2*a+2*k+2 = 2*a+2*(k+1) by omega]; exact fac

lemma estimates (D L : ℕ) (hd : 12 ≤ D)
    (htop : 16*D + 8 ≤ Nat.log 2 (Nat.log 2 L)) :
    2 * scale L + 2 * depth L + cost L ≤ L ∧
    3 * cost L + 1 ≤ scale L ∧
    D*(L+1) ≤ D*(2*scale L) + (L+1) ∧
    D*(Nat.log 2 L + 1) ≤ D*(depth L + 1) + (Nat.log 2 L + 1) := by
  let t := Nat.log 2 L
  let j := Nat.log 2 t
  change 16*D+8 ≤ j at htop
  have ht := Nat.log_le_self 2 t
  change j ≤ t at ht
  have hl : t ≤ L := Nat.log_le_self _ _
  have js := (sq_le_pow_two j (by omega)).trans (Nat.pow_log_le_self 2 (x := t) (by omega))
  change j^2 ≤ t at js
  have kj : D*(2*(j+1)) ≤ t := by nlinarith
  have kt : depth L + 2*(j+1) = t := by
    change t - 2*(j+1) + 2*(j+1) = t
    exact Nat.sub_add_cancel (by nlinarith)
  have ksmall : D*(t+1) ≤ D*(depth L+1) + (t+1) := by
    nlinarith [congrArg (fun x => D*x) kt]
  have bt : 4*D*cost L ≤ L := by
    have hsq : 8*D*(t+2) ≤ 2^(2*(j+1)) := by
      have u : t < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      rw [mul_comm 2, pow_mul]
      exact le_trans (b := t^2) (by nlinarith) (Nat.pow_le_pow_left u.le 2)
    calc
      _ = 2^depth L * (8*D*(t+2)) := by unfold cost; dsimp [t]; rw [pow_succ]; ring
      _ ≤ 2^depth L * 2^(2*(j+1)) := Nat.mul_le_mul_left _ hsq
      _ = 2^t := by rw [← pow_add, kt]
      _ ≤ _ := Nat.pow_log_le_self 2 (by omega)
  have bc : t+2 ≤ cost L :=
    Nat.le_mul_of_pos_right _ (show 0 < (2:ℕ)^(depth L+1) by positivity)
  have ha : 2*scale L + 2*depth L + cost L ≤ L ∧
      L ≤ 2*scale L + 2*depth L + cost L + 1 := by
    have : 48*cost L ≤ L := by nlinarith
    unfold scale
    omega
  refine ⟨ha.1, ?_, ?_, ksmall⟩
  · have : 48*cost L ≤ L := by nlinarith
    omega
  · have hx : L+1 ≤ 2*scale L + 4*cost L := by omega
    nlinarith [Nat.mul_le_mul_left D hx]

lemma size_and_margin (L : ℕ) (h : 2*scale L + 2*depth L + cost L ≤ L)
    (hm : 3*cost L + 1 ≤ scale L) :
    Fintype.card (family (scale L) (depth L)).Party ≤ 2^L ∧
    2 * width (scale L) (depth L)^3 ≤ 2^scale L := by
  have bound : width (scale L) (depth L) ≤ 2^cost L := by
    apply (width_bound _ _ L (Nat.log 2 L) (by omega)
      (Nat.lt_pow_succ_log_self (by decide) _)).trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  constructor
  · rw [Words.party_count]
    apply (Nat.mul_le_mul_right _ bound).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left bound 3)).trans
    rw [← pow_mul, mul_comm 2, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def target (δ : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ ((1/2-δ) * logb 2 (logb 2 n))

lemma floor_log_bound (n : ℕ) : logb 2 n < (Nat.log 2 n : ℝ)+1 := by
  have h := Nat.lt_floor_add_one (logb (↑(2:ℕ)) (n:ℝ))
  rw [Real.natFloor_logb_natCast] at h
  norm_num at h
  exact h

lemma exponent_arith (D L t a k : ℝ) (δ : ℝ)
    (hD : 12 ≤ D) (hd : 1 ≤ D*δ) (hl : 0 ≤ L) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (h1 : D*(L+1) ≤ D*(2*a)+(L+1)) (h2 : D*(t+1) ≤ D*(k+1)+(t+1)) :
    (1/2-δ)*(t+1)*(L+1) ≤ a*(k+1) := by
  have h3 : (D-1)*(L+1) ≤ D*(2*a) := by linarith
  have h4 : (D-1)*(t+1) ≤ D*(k+1) := by linarith
  have h5 := mul_le_mul h3 h4 (by nlinarith) (by positivity)
  have h6 : (1-2*δ)*D^2 ≤ (D-1)^2 := by nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ D by linarith)]
  have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (L+1)*(t+1) by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*D^2 by positivity)
  linarith

lemma target_le (D n : ℕ) (δ : ℝ) (hd : 12 ≤ D) (hd' : 1 ≤ (D:ℝ)*δ)
    (hn : 2 ≤ n) (L : ℕ) (hL : L = Nat.log 2 n)
    (h1 : D*(L+1) ≤ D*(2*scale L)+(L+1))
    (h2 : D*(Nat.log 2 L+1) ≤ D*(depth L+1)+(Nat.log 2 L+1)) :
    target δ n ≤ (2:ℝ)^(scale L*(depth L+1)) := by
  have hb : (1:ℝ) < 2 := by norm_num
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ logb 2 n := by
    simpa using logb_le_logb_of_le hb (by norm_num : (0:ℝ)<2) hn'
  have hy : 0 ≤ logb 2 (logb 2 n) := logb_nonneg hb hx
  have hl : logb 2 n ≤ (L:ℝ)+1 := hL ▸ (floor_log_bound n).le
  have ht : logb 2 (logb 2 n) ≤ (Nat.log 2 L:ℝ)+1 := by
    have hpow : (L:ℝ)+1 ≤ (2:ℝ)^(Nat.log 2 L+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) L
    have h := logb_le_logb_of_le hb (by linarith : 0 < logb 2 n) (hl.trans hpow)
    simpa [Real.logb_pow] using h
  unfold target
  conv_lhs =>
    lhs
    rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (by linarith : 0 < (n:ℝ))]
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hb.le
  push_cast
  rw [mul_comm (logb 2 n)]
  by_cases h : 0 ≤ 1/2 - δ
  · apply le_trans _ (exponent_arith (D:ℝ) L (Nat.log 2 L) (scale L) (depth L) δ
      (by exact_mod_cast hd) hd' (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast h1) (by exact_mod_cast h2))
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht h) hl (by linarith) (by positivity)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hy) (by linarith)) (by positivity)

def aOf (n : ℕ) := scale (Nat.log 2 n)
def kOf (n : ℕ) := depth (Nat.log 2 n)

theorem eventually_parameters {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ aOf n ∧
      Fintype.card (family (aOf n) (kOf n)).Party ≤ n ∧
      2 * width (aOf n) (kOf n)^3 ≤ 2^aOf n ∧
      target δ n ≤ (2:ℝ)^(aOf n*(kOf n+1)) := by
  obtain ⟨d,h⟩ := exists_nat_gt (1/δ)
  let D := d + 12
  have hd : 12 ≤ D := by omega
  have hd' : 1 ≤ (D:ℝ)*δ := by
    apply (div_le_iff₀ hδ).mp
    exact h.le.trans (by exact_mod_cast show d ≤ D by omega)
  filter_upwards [eventually_ge_atTop (2^(2^(2^(16*D+8))) : ℕ),
      eventually_ge_atTop (2:ℕ)] with n hn hn'
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_log_of_pow_le (by decide : 1 < 2) hn))
  obtain ⟨h0,hm,h1,h2⟩ := estimates D _ hd ht
  obtain ⟨hs,hw⟩ := size_and_margin _ h0 hm
  exact ⟨by unfold aOf; omega, hs.trans (Nat.pow_log_le_self _ (by omega)), hw,
    target_le D n δ hd hd' hn' _ rfl h1 h2⟩

end Secrets
  
