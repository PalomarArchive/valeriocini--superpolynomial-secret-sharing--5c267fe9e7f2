module

public import Words.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! Limit from finite restrictions to countable laws, including unbounded
share entropy. The atoms are the positive-probability outcomes of the
joint distribution. An observation is its partition of these atoms. -/

noncomputable section
namespace Secrets
open Finset Filter Real
open scoped Classical Topology

structure Law (Ω : Type) where
  p : Ω → ℝ
  pos : ∀ i, 0 < p i
  norm : HasSum p 1

namespace Law
variable {Ω : Type} (μ : Law Ω)

def prob (A : Obs Ω) (i : Ω) : ℝ := ∑' j, if same A i j then μ.p j else 0
def surprise (A B : Obs Ω) (i : Ω) :=
  μ.p i * (log (μ.prob B i) - log (μ.prob (A ⊔ B) i))

def HasEntropy (A : Obs Ω) (x : ℝ) : Prop := HasSum (μ.surprise A ⊥) x
def AtLeast (A : Obs Ω) (x : ℝ) : Prop := ∀ y, μ.HasEntropy A y → x ≤ y

/-- At each outcome the summand is p(i) times the negative log probability
of the cell of A. -/
theorem surprise_bot (A : Obs Ω) (i : Ω) :
    μ.surprise A ⊥ i = -μ.p i * log (μ.prob A i) := by
  have h : μ.prob ⊥ i = 1 := by simp [prob,μ.norm.tsum_eq]
  simp [surprise,h]

theorem term_sum (A : Obs Ω) (i : Ω) :
    HasSum (fun j => if same A i j then μ.p j else 0) (μ.prob A i) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) μ.norm.summable
  · split <;> first | exact (μ.pos j).le | rfl
  · split <;> first | exact (μ.pos j).le | rfl

theorem prob_pos (A : Obs Ω) (i : Ω) : 0 < μ.prob A i := by
  have h := (μ.term_sum A i).summable
  apply lt_of_lt_of_le _ (h.le_tsum i (fun j _ => by split; exact (μ.pos j).le; exact le_rfl))
  simpa using μ.pos i

theorem mass_limit (A : Obs Ω) (i : Ω) :
    Tendsto (fun s => Shannon.mass μ.p s A i) atTop (𝓝 (μ.prob A i)) := by
  simpa only [HasSum,SummationFilter.unconditional_filter,Shannon.mass,cell,Finset.sum_filter]
    using μ.term_sum A i

theorem loss_limit (A B : Obs Ω) (i : Ω) :
    Tendsto (fun s => Shannon.loss μ.p s A B i) atTop (𝓝 (μ.surprise A B i)) := by
  exact tendsto_const_nhds.mul (((μ.mass_limit B i).log (μ.prob_pos B i).ne').sub
    ((μ.mass_limit (A ⊔ B) i).log (μ.prob_pos _ i).ne'))

theorem surprise_nonneg (A B : Obs Ω) (i : Ω) : 0 ≤ μ.surprise A B i := by
  apply ge_of_tendsto (μ.loss_limit A B i)
  filter_upwards [eventually_ge_atTop ({i} : Finset Ω)] with s hs
  exact Shannon.nonneg μ.pos A B (hs (mem_singleton_self _))

def restrict (s : Finset Ω) := Shannon.finite μ.pos s

theorem restrict_eq (s : Finset Ω) (A B : Obs Ω) :
    (μ.restrict s).C A B = ∑ i ∈ s, Shannon.loss μ.p s A B i :=
  Shannon.chain .. 

theorem cross (s : Finset Ω) (A B : Obs Ω) :
    (μ.restrict s).C A B ≤ ∑ i ∈ s, μ.surprise A B i := by
  rw [μ.restrict_eq]
  apply ge_of_tendsto (tendsto_finsetSum s (fun i _ => μ.loss_limit A B i))
  filter_upwards [eventually_ge_atTop s] with t ht
  exact Shannon.compare μ.pos ht A le_rfl

theorem restrict_le {A B : Obs Ω} {x : ℝ} (h : HasSum (μ.surprise A B) x) (s : Finset Ω) :
    (μ.restrict s).C A B ≤ x :=
  (μ.cross s A B).trans (h.tsum_eq ▸ h.summable.sum_le_tsum s (fun i _ => μ.surprise_nonneg A B i))

/-- The limit is of the laws, before imposing any perfect scheme hypotheses. -/
theorem limit {A B : Obs Ω} {x : ℝ} (h : HasSum (μ.surprise A B) x) :
    Tendsto (fun s => (μ.restrict s).C A B) atTop (𝓝 x) := by
  have hb : BddAbove (Set.range fun s => (μ.restrict s).C A B) :=
    ⟨x,by rintro _ ⟨s,rfl⟩; exact μ.restrict_le h s⟩
  have lim := tendsto_atTop_ciSup (f := fun s => (μ.restrict s).C A B)
    (Shannon.increasing μ.pos) hb
  have eq : (⨆ s, (μ.restrict s).C A B) = x := by
    refine le_antisymm (ciSup_le (μ.restrict_le h)) ?_
    apply le_of_tendsto h
    apply Eventually.of_forall
    intro u
    apply le_of_tendsto_of_tendsto (tendsto_finsetSum u fun i _ => μ.loss_limit A B i) lim
    filter_upwards [eventually_ge_atTop u] with s hs
    rw [μ.restrict_eq]
    exact sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => Shannon.nonneg μ.pos A B hi)
  rwa [eq] at lim

theorem entropy_limit {A : Obs Ω} {x : ℝ} (h : μ.HasEntropy A x) :
    Tendsto (fun s => (μ.restrict s).H A) atTop (𝓝 x) := by
  simpa only [Entropy.C_bot] using μ.limit h

theorem entropy_le {A : Obs Ω} {x : ℝ} (h : μ.HasEntropy A x) (s : Finset Ω) :
    (μ.restrict s).H A ≤ x := by simpa using μ.restrict_le h s

theorem entropy_nonneg {A : Obs Ω} {x : ℝ} (h : μ.HasEntropy A x) : 0 ≤ x :=
  (μ.entropy_le h ∅).trans' (by simp [restrict,Shannon.finite,Shannon.ent])

theorem infinite {A : Obs Ω} (h : ¬Summable (μ.surprise A ⊥)) (x : ℝ) :
    μ.AtLeast A x := fun _ h' => (h h'.summable).elim

end Law

/-- Perfect secret sharing. The secret and each share can have different
discrete alphabets. Only the induced observations on the joint atoms matter. -/
structure Perfect {P Ω : Type} (G : Access P) (μ : Law Ω) (S : Obs Ω)
    (X : P → Obs Ω) (h : ℝ) : Prop where
  positive : 0 < h
  secret : μ.HasEntropy S h
  correctness : ∀ A, G.auth A → HasSum (μ.surprise S (joinOn X A)) 0
  privacy : ∀ A, ¬G.auth A → HasSum (μ.surprise S (joinOn X A)) h

end Secrets
