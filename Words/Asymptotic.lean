module

public import Words.Theorem

@[expose] public section

/-! Theorem 1 with a single error sequence tending to zero. -/
noncomputable section
namespace Secrets
open Filter Real
open scoped Classical Topology

/-- The order of quantifiers is uniform in the secret sharing scheme.
The same access structure works for all laws at a given n. -/
theorem theorem_one_asymptotic :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∃ Γ : Access (Fin n),
        ∀ {Ω : Type} (μ : Law Ω) (S : Obs Ω) (X : Fin n → Obs Ω) (h : ℝ),
          Perfect Γ μ S X h →
            ∃ i, μ.AtLeast (X i) ((n:ℝ) ^ ((1/2 - ε n) * logb 2 (logb 2 n)) * h) := by
  let δ : ℕ → ℝ := fun k => 1 / ((k:ℝ)+1)
  let P (n k : ℕ) := ∃ hn : Fits n,
    ∀ {Ω : Type} (μ : Law Ω) (S : Obs Ω) (X : Fin n → Obs Ω) (h : ℝ),
      Perfect (accessN n hn) μ S X h → ∃ i, μ.AtLeast (X i) (target (δ k) n * h)
  have he (k : ℕ) : ∀ᶠ n in atTop, P n k := theorem_one (δ k) (by unfold δ; positivity)
  let f : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop k,he k] with n hn h
    exact Nat.le_findGreatest hn h
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨δ ∘ f,hd.comp hf,?_⟩
  filter_upwards [he 0] with n hn
  obtain ⟨h,h'⟩ := (show P n (f n) from Nat.findGreatest_spec (Nat.zero_le n) hn)
  exact ⟨accessN n h,h'⟩

end Secrets
