module

public import Words.Parameters
public import Words.Discrete
public import Words.Base
public import Words.Sampling

@[expose] public section

/-! Specialization of Lemma 3 to Theorem 1. -/

noncomputable section
namespace Secrets
open Filter Finset
open scoped Classical Topology

def factor (a k : ℕ) : ℝ := (width a k : ℝ)^3 / (2:ℝ)^a
def denom (a k : ℕ) : ℝ := ((2:ℝ)^a)^(k+1)

/-- Lemma 3 on finite distributions, with no scheme hypotheses. The ambient
type is arbitrary. Only the finite restriction s carries mass. -/
def FiniteGap (a k : ℕ) := ∀ {Ω : Type} (p : Ω → ℝ) (hp : ∀ i, 0 < p i)
    (s : Finset Ω), GapBound (family a k) (Shannon.finite hp s) (factor a k) (denom a k)

theorem base_case (a : ℕ) : FiniteGap a 0 := by
  intro Ω p hp s S X J d hd h
  let E := Shannon.finite hp s
  change gap (base (2*a)) E S X J ≤ _ 
  apply (Base.bound E S X J d hd h).trans
  change _ ≤ factor a 0 * (E.C S J + d/denom a 0)
  unfold factor denom
  rw [width, pow_one, mul_comm 2 a, pow_mul]
  have hw : 1 ≤ ((↑(2*(2*a)+1 : ℕ):ℝ)^3) := one_le_pow₀ (by norm_cast; omega)
  have hc : (4:ℝ)*(2*a) ≤ (↑(2*(2*a)+1 : ℕ):ℝ)^3 := by
    push_cast
    nlinarith [show 0 ≤ (a:ℝ)^3 by positivity]
  have hm : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
  have hh := E.C_nonneg S J
  have he := mul_le_mul_of_nonneg_right ((one_le_mul_of_one_le_of_one_le hw hm)) hh
  have he' := mul_le_mul_of_nonneg_right hc hd
  push_cast at *
  field_simp
  nlinarith only [he,he']

theorem join_map {V P Q : Type} [SemilatticeSup V] [OrderBot V]
    (e : Q ↪ P) (X : P → V) (u : Finset Q) :
    joinOn X (u.map e) = joinOn (X ∘ e) u := by simp [joinOn,Finset.sup_map]

theorem gap_limit {Ω P : Type} {W : Words} (e : W.Party ↪ P)
    {μ : Law Ω} {S : Obs Ω} {X : P → Obs Ω} {h : ℝ}
    (scheme : Perfect (W.access e) μ S X h) :
    Tendsto (fun s => gap W (μ.restrict s) S (X ∘ e) ⊥) atTop (𝓝 h) := by
  have hh : Tendsto (fun s => gap W (μ.restrict s) S (X ∘ e) ⊥)
      atTop (𝓝 (avg fun _ : W.Seed => h)) := by
    unfold gap avg
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro q _
    have hl := μ.limit (scheme.privacy _ (W.unauthorized e q))
    have hr := μ.limit (scheme.correctness _ (W.authorized e q))
    simpa only [join_map,sup_bot_eq,sub_zero] using hl.sub hr
  simpa only [avg_const] using hh

theorem finite_ratio {Ω P : Type} {a k : ℕ} (hgap : FiniteGap a k)
    (e : (family a k).Party ↪ P)
    {μ : Law Ω} {S : Obs Ω} {X : P → Obs Ω} {h d : ℝ}
    (scheme : Perfect ((family a k).access e) μ S X h)
    (hd : 0 ≤ d) (hs : ∀ i, ∃ y, μ.HasEntropy (X i) y ∧ y ≤ d) :
    ((2:ℝ)^a - (width a k:ℝ)^3) * denom a k * h ≤ (width a k:ℝ)^3 * d := by
  have hineq : h ≤ factor a k * (h+d/denom a k) := by
    apply le_of_tendsto_of_tendsto (gap_limit e scheme)
      (tendsto_const_nhds.mul ((μ.entropy_limit scheme.secret).add tendsto_const_nhds))
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [← (μ.restrict s).C_bot S]
    apply hgap μ.p μ.pos s S (X ∘ e) ⊥ d hd
    apply Entropy.budget_entropy
    intro i
    obtain ⟨y,hy,hyd⟩ := hs (e i)
    exact (μ.entropy_le hy s).trans hyd
  have hb : 0 < denom a k := by unfold denom; positivity
  unfold factor at hineq
  field_simp at hineq
  linarith

theorem large_share {Ω P : Type} [Fintype P] {a k : ℕ} (hgap : FiniteGap a k)
    (e : (family a k).Party ↪ P)
    (hw : 2 * width a k ^ 3 ≤ 2^a)
    {μ : Law Ω} {S : Obs Ω} {X : P → Obs Ω} {h : ℝ}
    (scheme : Perfect ((family a k).access e) μ S X h) :
    ∃ i, μ.AtLeast (X i) (denom a k*h) := by
  by_contra! hsmall
  unfold Law.AtLeast at hsmall
  push Not at hsmall
  choose y hy using hsmall
  obtain ⟨q⟩ := (family a k).ns
  obtain ⟨p,hp,_⟩ := (family a k).intersect q q
  obtain ⟨i,_,hi⟩ := exists_max_image univ y ⟨e p,mem_univ _⟩
  have h1 := finite_ratio hgap e scheme (μ.entropy_nonneg (hy i).1)
    (fun j => ⟨_,(hy j).1,hi j (mem_univ _)⟩)
  have hw' : 2*(width a k:ℝ)^3 ≤ (2:ℝ)^a := by exact_mod_cast hw
  have hpw : 0 < (width a k:ℝ)^3 := by have := width_pos a k; positivity
  have hd : 0 < denom a k := by unfold denom; positivity
  have hh := scheme.positive
  have h2 := mul_le_mul_of_nonneg_right (show (width a k:ℝ)^3 ≤ (2:ℝ)^a-(width a k:ℝ)^3
    by linarith) (show 0 ≤ denom a k*h by positivity)
  linarith only [h1,h2,mul_lt_mul_of_pos_left (hy i).2 hpw]

def Fits (n : ℕ) := Fintype.card (family (aOf n) (kOf n)).Party ≤ n

def embed (n : ℕ) (hn : Fits n) : (family (aOf n) (kOf n)).Party ↪ Fin n :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn))

/-- The family, chosen before the exponent loss δ and before the law. -/
def accessN (n : ℕ) (hn : Fits n) : Access (Fin n) :=
  (family (aOf n) (kOf n)).access (embed n hn)

def Statement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ hn : Fits n,
    ∀ {Ω : Type} (μ : Law Ω) (S : Obs Ω) (X : Fin n → Obs Ω) (h : ℝ),
      Perfect (accessN n hn) μ S X h → ∃ i, μ.AtLeast (X i) (target δ n * h)

theorem theorem_one_of_finite_gap (hgap : ∀ a k, 1 ≤ a → FiniteGap a k) : Statement := by
  intro δ hδ
  filter_upwards [eventually_parameters hδ] with n hn
  obtain ⟨ha,hsize,hw,hexp⟩ := hn
  refine ⟨hsize,?_⟩
  intro Ω μ S X h scheme
  obtain ⟨i,hi⟩ := large_share (hgap _ _ ha) (embed n hsize) hw scheme
  refine ⟨i,fun y hy => le_trans ?_ (hi y hy)⟩
  apply mul_le_mul_of_nonneg_right _ scheme.positive.le
  rwa [denom, ← pow_mul]

end Secrets
