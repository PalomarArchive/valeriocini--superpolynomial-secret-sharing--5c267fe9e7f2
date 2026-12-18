module

public import Words.Reduction
public import Words.LemmaFour

@[expose] public section

/-! Section 5. Arithmetic and entropy bookkeeping for the two applications
of the induction hypothesis. -/
noncomputable section
namespace Secrets
open Finset
open scoped Classical

lemma scalar {w W m B h d η : ℝ} (hw : 1 ≤ w) (hW : 2*w^2 ≤ W)
    (hm : 2 ≤ m) (hb : m ≤ B) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (he : η ≤ 2*W*d/m^2) :
    w*(w^3/m*(h+(d/m+η)/B)) + w^3/m*(h+m*(h+w*η)/B) ≤
    W^3/m*(h+d/(m*B)) := by
  have pm : 0 < m := by linarith
  have pb : 0 < B := by linarith
  have pw : 0 < w := by linarith
  have hw' : 1 ≤ W := by nlinarith
  have pW : 0 < W := by linarith
  have h0 : w+2 ≤ 4*w*W := by nlinarith
  have h1 : w*(1+3*W) ≤ 4*w*W := by nlinarith
  have h2 : 4*w*W*w^3 ≤ W^3 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hW 2) pW.le
    linarith
  have pe : m*η ≤ W*d := by
    have hx := (le_div_iff₀ (by positivity : 0 < m^2)).mp he
    apply le_of_mul_le_mul_left _ pm
    nlinarith only [hx,mul_le_mul_of_nonneg_right hm (show 0 ≤ W*d by positivity)]
  have he' := (le_div_iff₀ (by positivity : 0 < m^2)).mp he
  calc
    _ = w^3/m * (w*(h+(d/m+η)/B) + h+m*(h+w*η)/B) := by ring
    _ ≤ w^3/m * ((w+2)*h + w*(1+3*W)*(d/(m*B))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      linarith only [mul_le_mul_of_nonneg_left pe pw.le,
        mul_le_mul_of_nonneg_left he' pw.le,
        mul_le_mul_of_nonneg_right hb (show 0 ≤ m*h by positivity)]
    _ ≤ w^3/m * (4*w*W*h + 4*w*W*(d/(m*B))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h0 hh)
        (mul_le_mul_of_nonneg_right h1 (by positivity))) (by positivity)
    _ = (4*w*W*w^3)/m*(h+d/(m*B)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 pm.le) (by positivity)

lemma telescope (H : ℕ → ℝ) (c : ℝ) (n : ℕ)
    (h : ∀ i < n, H (i+1) - H i ≤ c) :
    H n - H 0 ≤ n*c := by
  rw [← sum_range_sub H]
  exact (sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)).trans_eq (by simp)

variable {V : Type} [SemilatticeSup V] [OrderBot V]

/-- Postprocessing with independent randomness. -/
lemma data_processing (E : Entropy V) (x y z j : V) (h : E.I x y (z ⊔ j) = 0) :
    E.I x y j ≤ E.I x z j := by
  apply (E.I_mono x (le_sup_left (b := z)) j).trans
  rw [E.I_chain',h,zero_add]

lemma process_C (E : Entropy V) (x y z j : V) (h : E.I x y (z ⊔ j) = 0) :
    E.C x (z ⊔ j) ≤ E.C x (y ⊔ j) := by
  have hh := data_processing E x y z j h
  unfold Entropy.I at hh
  linarith

/-- Page 7. P contains K⁺. Adding all the original shares and all
other messages does not affect the entropy of M once (Y,K⁺) is known. -/
lemma message_processing (E : Entropy V) (M N P K Y X : V) (hk : K ≤ P)
    (hN : E.I M N (X ⊔ P) = 0) (hX : E.C M (X ⊔ P) = E.C M (Y ⊔ K)) :
    E.I M N P ≤ E.I M Y K := by
  apply (data_processing E M N X P hN).trans
  rw [Entropy.I,Entropy.I,hX]
  exact sub_le_sub_right (E.C_anti _ hk) _

/-- The selected and complementary message tests, before the final
application of the induction hypothesis. -/
def test (W : Words) (E : Entropy V) (S : V) (M : W.Party → V) (P : V) (b : Bool) :=
  avg fun u => E.C S (joinOn M (if b then W.word u else (W.word u)ᶜ) ⊔ P)

lemma test_sub (W : Words) (E : Entropy V) (S : V) (M : W.Party → V) (P : V) :
    test W E S M P false - test W E S M P true = gap W E S M P := by
  simp only [test,Bool.false_eq_true,↓reduceIte,← avg_sub,gap]

/-- Once a joint experiment, public view, and messages have been supplied,
the estimates here suffice for the recursive step. -/
structure Replacement (W : Words) (δ h d m B w W' : ℝ) where
  Ω : Type
  p : Ω → ℝ
  hp : ∀ i, 0 < p i
  s : Finset Ω
  S : Obs Ω
  P : Obs Ω
  M : W.Party → Obs Ω
  H : ℕ → ℝ
  η : ℝ
  nonneg : 0 ≤ η
  small : η ≤ 2*W'*d/m^2
  rows : (Fintype.card W.I : ℝ) = w
  secret : (Shannon.finite hp s).C S P ≤ h
  cost : (Shannon.finite hp s).Budget M P (m*(h+w*η))
  final : H (Fintype.card W.I) = test W (Shannon.finite hp s) S M P true
  simulation : δ + H 0 ≤ test W (Shannon.finite hp s) S M P false
  row : ∀ i < Fintype.card W.I, H (i+1) - H i ≤ w^3/m*(h+(d/m+η)/B)

theorem compose {W : Words} {δ h d m B w W' : ℝ} (hw : 1 ≤ w) (hW : 2*w^2 ≤ W')
    (hm : 2 ≤ m) (hb : m ≤ B) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (ih : Universal W (w^3/m) B) (r : Replacement W δ h d m B w W') :
    δ ≤ W'^3/m*(h+d/(m*B)) := by
  have pw : 0 < w := by linarith
  have pm : 0 < m := by linarith
  have hη := r.nonneg
  have h1 := telescope r.H _ _ r.row
  rw [r.rows,r.final] at h1
  have h2 := ih _ r.hp r.s r.S r.M r.P _ (by positivity) r.cost
  rw [← test_sub] at h2
  apply le_trans _ (scalar hw hW hm hb hh hd r.small)
  have he := mul_le_mul_of_nonneg_left r.secret (show 0 ≤ w^3/m by positivity)
  linarith only [he,h1,h2,r.simulation]

def Step : Prop := ∀ a k : ℕ, 1 ≤ a → FiniteGap a k → FiniteGap a (k+1)

theorem theorem_one_of_step (step_proof : Step) : Statement := by
  apply theorem_one_of_finite_gap
  intro a k ha
  induction k with
  | zero => exact base_case a
  | succ k ih => exact step_proof a k ha ih

def RowConstruction : Prop :=
  ∀ (a k : ℕ), 1 ≤ a → FiniteGap a k →
  ∀ {Ω : Type} (p : Ω → ℝ) (hp : ∀ i, 0 < p i) (s : Finset Ω)
    (S : Obs Ω) (X : (family a (k+1)).Party → Obs Ω) (J : Obs Ω)
    (d : ℝ), 0 ≤ d → (Shannon.finite hp s).Budget X J d →
    Nonempty (Replacement (family a k) (gap (family a (k+1)) (Shannon.finite hp s) S X J)
      ((Shannon.finite hp s).C S J) d (2^a) (denom a k) (width a k) (width a (k+1)))

theorem step_of_rows (hr : RowConstruction) : Step := by
  intro a k ha ih Ω p hp s S X J d hd hD
  obtain ⟨r⟩ := hr a k ha ih p hp s S X J d hd hD
  have hw : (1:ℝ) ≤ width a k := by exact_mod_cast width_pos a k
  have hW : (2:ℝ)*(width a k:ℝ)^2 ≤ width a (k+1) := by
    exact_mod_cast show 2*width a k^2 ≤ width a (k+1) from by
      rw [width,mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have hm : (2:ℝ) ≤ 2^a := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha
  have hb : (2:ℝ)^a ≤ denom a k := by
    unfold denom
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2^a by linarith) (show 1 ≤ k+1 by omega)
  have he : denom a (k+1) = 2^a * denom a k := by unfold denom; rw [pow_succ' _ (k+1)]
  rw [he]
  exact compose hw hW hm hb ((Shannon.finite hp s).C_nonneg S J) hd ih r

theorem theorem_one_of_rows (hr : RowConstruction) : Statement :=
  theorem_one_of_step (step_of_rows hr)

end Secrets
