module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Setoid.Basic

@[expose] public section

/-!
# A superpolynomial lower bound for perfect secret sharing

This file states the main theorem and the definitions it uses.

**Setting.** A discrete probability law is given by its atoms: a type `Ω` of
outcomes, each with strictly positive mass, the masses summing to `1`. A discrete
random variable on these atoms is represented only through the partition of `Ω`
into its level sets (outcomes on which it takes the same value); such a
partition is an *observation*. Two observations `A ⊔ B` combine to the joint
observation (the common refinement), and `⊥` is the trivial observation.

**Entropy.** For observations `A` and `B`, the conditional entropy
`H(A | B) = ∑_ω p(ω) · (log P(cell of ω under B) - log P(cell of ω under A ⊔ B))`
(natural logarithm) is expressed by `HasSum (μ.surprise A B) x`, meaning that
the series of nonnegative terms converges to `x`. The Shannon entropy is
`H(A) = H(A | ⊥)`. An observation with no finite entropy value has infinite
entropy; `μ.AtLeast A x` says that the entropy of `A` is at least `x`, and
holds in particular when the entropy is infinite.

**Secret sharing.** An access structure on a set of parties `P` is a nonempty,
upward-closed family of finite sets of parties (the authorized sets) that does
not contain `∅`. A perfect secret-sharing scheme for it consists of a secret
`S` with entropy `h ∈ (0, ∞)` and shares `X i`, such that every authorized set of
shares determines the secret (`H(S | X_A) = 0`) and every unauthorized set
reveals nothing about it (`H(S | X_A) = H(S)`).

**Main theorem.** There is a sequence `ε n → 0` such that for all sufficiently
large `n` there is an access structure on `n` parties for which every perfect
scheme has a share `X i` with
`H(X i) ≥ n ^ ((1/2 - ε n) · log₂ log₂ n) · H(S)`.
The bound is a ratio of entropies, so it does not depend on the base of the
logarithm used for entropy.
-/

noncomputable section
namespace Secrets

section Observations
open Finset Real
open scoped Classical

variable {Ω : Type}

/-- An observation of an outcome space `Ω`: a partition of `Ω` into the level
sets of a random variable, as an equivalence relation. The order is reversed
(`OrderDual`) so that `A ⊔ B` is the joint observation (common refinement of
the partitions) and `⊥` is the trivial observation (one cell). -/
abbrev Obs (Ω : Type) := OrderDual (Setoid Ω)

/-- `same A i j` holds when the outcomes `i` and `j` lie in the same cell of the
observation `A`, i.e. the observed random variable takes the same value. -/
def same (A : Obs Ω) (i j : Ω) : Prop := (OrderDual.ofDual A).r i j

end Observations

section Join
open Finset
open scoped Classical

variable {V : Type*} [SemilatticeSup V] [OrderBot V]

/-- The joint observation of the family `X` restricted to the finite set `s`
(the join of `X i` over `i ∈ s`); for `s = ∅` it is `⊥`. -/
def joinOn {ι : Type*} (X : ι → V) (s : Finset ι) := s.sup X

end Join

section AccessStructures
open Fintype
open scoped Classical

/-- A monotone access structure on the parties `P`: a family `auth` of finite
sets of parties (the authorized sets) that is upward closed, nonempty, and does
not contain the empty set. -/
structure Access (P : Type) where
  /-- `auth A` holds when the set of parties `A` is authorized. -/
  auth : Finset P → Prop
  /-- Every superset of an authorized set is authorized. -/
  upwards : Monotone auth
  /-- Some set is authorized. -/
  nonempty : ∃ A, auth A
  /-- The empty set is not authorized. -/
  proper : ¬ auth ∅

end AccessStructures

section Laws
open Finset Filter Real
open scoped Classical Topology

/-- A discrete probability law on its atoms `Ω`: every outcome has strictly
positive mass `p i`, and the masses sum to `1`. -/
structure Law (Ω : Type) where
  /-- The mass of each outcome. -/
  p : Ω → ℝ
  /-- Every outcome has positive mass. -/
  pos : ∀ i, 0 < p i
  /-- The masses sum to one. -/
  norm : HasSum p 1

namespace Law
variable {Ω : Type} (μ : Law Ω)

/-- `μ.prob A i` is the probability of the cell of the observation `A`
containing the outcome `i`. -/
def prob (A : Obs Ω) (i : Ω) : ℝ := ∑' j, if same A i j then μ.p j else 0

/-- The summand of the conditional entropy `H(A | B)` at the outcome `i`:
`p(i) · (log P[B-cell of i] - log P[(A ⊔ B)-cell of i])`, that is,
`-p(i) · log P[A-cell of i | B-cell of i]` (natural logarithm). -/
def surprise (A B : Obs Ω) (i : Ω) :=
  μ.p i * (log (μ.prob B i) - log (μ.prob (A ⊔ B) i))

/-- `μ.HasEntropy A x`: the Shannon entropy of the observation `A` is finite
and equal to `x`. -/
def HasEntropy (A : Obs Ω) (x : ℝ) : Prop := HasSum (μ.surprise A ⊥) x

/-- `μ.AtLeast A x`: the Shannon entropy of `A` is at least `x`. Every finite
entropy value of `A` is at least `x`; this holds trivially when the entropy of
`A` is infinite. -/
def AtLeast (A : Obs Ω) (x : ℝ) : Prop := ∀ y, μ.HasEntropy A y → x ≤ y

end Law

/-- A perfect secret-sharing scheme for the access structure `G`, with secret
`S`, shares `X i` and secret entropy `h`, on the law `μ`:
the secret has entropy `h > 0`;
every authorized set `A` determines the secret, `H(S | X_A) = 0`;
every unauthorized set `A` reveals nothing, `H(S | X_A) = h = H(S)`. -/
structure Perfect {P Ω : Type} (G : Access P) (μ : Law Ω) (S : Obs Ω)
    (X : P → Obs Ω) (h : ℝ) : Prop where
  /-- The secret has positive entropy. -/
  positive : 0 < h
  /-- The secret has entropy `h`. -/
  secret : μ.HasEntropy S h
  /-- Correctness: `H(S | X_A) = 0` for every authorized `A`. -/
  correctness : ∀ A, G.auth A → HasSum (μ.surprise S (joinOn X A)) 0
  /-- Perfect privacy: `H(S | X_A) = h` for every unauthorized `A`. -/
  privacy : ∀ A, ¬G.auth A → HasSum (μ.surprise S (joinOn X A)) h

end Laws

section MainTheorem
open Filter Real
open scoped Classical Topology

/-- **Superpolynomial lower bound for perfect secret sharing.**
There is a sequence `ε n → 0` such that, for every sufficiently large `n`, there
is a monotone access structure `Γ` on `n` parties for which every perfect
secret-sharing scheme (on any discrete law) has a party `i` whose share has
entropy at least `n ^ ((1/2 - ε n) · log₂ log₂ n)` times the entropy of the
secret. The access structure is chosen before the scheme. -/
theorem theorem_one_asymptotic :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∃ Γ : Access (Fin n),
        ∀ {Ω : Type} (μ : Law Ω) (S : Obs Ω) (X : Fin n → Obs Ω) (h : ℝ),
          Perfect Γ μ S X h →
            ∃ i, μ.AtLeast (X i) ((n:ℝ) ^ ((1/2 - ε n) * logb 2 (logb 2 n)) * h) := by
  sorry

end MainTheorem

end Secrets
