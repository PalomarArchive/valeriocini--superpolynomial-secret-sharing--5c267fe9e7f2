module

public import Words.Locality

@[expose] public section

/-! A finite weighted experiment and its extensions. Locality is required
on every restriction defined before the messages are sampled. -/
noncomputable section
namespace Secrets
open Finset Conditional Shannon
open scoped Classical

variable {Ω Ξ Λ ι : Type} [Fintype ι] {m : ℕ}

lemma pull_mono (f : Ξ → Ω) {X Y : Obs Ω} (h : X ≤ Y) : pull f X ≤ pull f Y := by
  apply Setoid.le_def.mpr
  exact fun {_ _} h' => same_anti h h'

lemma Shannon.Maps.comp {p : Ω → ℝ} {q : Ξ → ℝ} {r : Λ → ℝ}
    {s : Finset Ω} {t : Finset Ξ} {u : Finset Λ} {f : Ξ → Ω} {g : Λ → Ξ}
    (h : Maps q t p s f) (k : Maps r u q t g) : Maps r u p s (f ∘ g) where
  mem _ hi := h.mem _ (k.mem _ hi)
  fiber x hx := by
    have e := k.integral (fun y => if f y = x then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,← sum_filter] at e
    exact e.trans (h.fiber x hx)

lemma Shannon.Maps.restrict {p : Ω → ℝ} {q : Ξ → ℝ} {s : Finset Ω}
    {t : Finset Ξ} {f : Ξ → Ω} (h : Maps q t p s f) (v : Finset Ω) (hv : v ⊆ s) :
    Maps q (t.filter fun i => f i ∈ v) p v f where
  mem _ hi := (mem_filter.mp hi).2
  fiber x hx := by
    rw [filter_filter]
    refine Eq.trans ?_ (h.fiber x (hv hx))
    apply sum_congr _ (by intros; rfl)
    apply filter_congr
    intro i _
    exact and_iff_right_of_imp (fun e => e.symm ▸ hx)

lemma Shannon.Maps.onto {p : Ω → ℝ} {q : Ξ → ℝ} {s : Finset Ω}
    {t : Finset Ξ} {f : Ξ → Ω} (h : Maps q t p s f) (hp : ∀ i, 0 < p i)
    {x} (hx : x ∈ s) : ∃ i ∈ t, f i = x := by
  by_contra! h'
  have e := h.fiber x hx
  rw [filter_eq_empty_iff.mpr h',sum_empty] at e
  exact (hp x).ne e

structure Dealer (Ω ι : Type) where
  s : Finset Ω
  p : Ω → ℝ
  hp : ∀ x, 0 < p x
  full : Obs Ω
  input : ι → Obs Ω
  reads : ∀ i, input i ≤ full

structure Experiment (D : Dealer Ω ι) where
  State : Type
  t : Finset State
  q : State → ℝ
  hq : ∀ i, 0 < q i
  f : State → Ω
  proj : Maps q t D.p D.s f
  M : ι → Obs State
  local_on : ∀ v : Finset Ω, v ⊆ D.s →
    Local (finite hq (t.filter fun i => f i ∈ v)) M (fun j => pull f (D.input j)) (pull f D.full)

namespace Experiment
variable (D : Dealer Ω ι)

def initial : Experiment D where
  State := Ω
  t := D.s
  q := D.p
  hq := D.hp
  f := id
  proj := Append.id_maps fun _ _ => rfl
  M := fun _ => ⊥
  local_on _ _ _ := by simp

variable {D} (e : Experiment D)
def onSet (v : Finset Ω) := e.t.filter (fun i => e.f i ∈ v)
def law (v : Finset Ω) := finite e.hq (e.onSet v)
def old (A : Obs Ω) := pull e.f A

lemma on_all : e.onSet D.s = e.t := filter_true_of_mem e.proj.mem

lemma local_all : Local (finite e.hq e.t) e.M (fun j => e.old (D.input j)) (e.old D.full) := by
  have h := e.local_on D.s (Subset.refl _)
  rw [show (e.t.filter fun i => e.f i ∈ D.s) = e.t from e.on_all] at h
  exact h

lemma covers (i : ι) {u v : Finset Ω} (hu : u ⊆ D.s) (c : Append.Covers D.s u (D.input i)) :
    Append.Covers (e.onSet v) (e.onSet u) (e.old (D.input i)) := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := c (e.f x) (e.proj.mem _ (mem_filter.mp hx).1)
  obtain ⟨z,hz,rfl⟩ := e.proj.onto D.hp (hu hy)
  exact ⟨z,mem_filter.mpr ⟨hz,hy⟩,hxy⟩

lemma covers_all (i : ι) {u : Finset Ω} (hu : u ⊆ D.s) (c : Append.Covers D.s u (D.input i)) :
    Append.Covers e.t (e.onSet u) (e.old (D.input i)) := by
  rw [← e.on_all]
  exact e.covers i hu c

def add (i : ι) (u : Finset Ω) (hu : u ⊆ D.s) (c : Append.Covers D.s u (D.input i))
    (r : Fin m) (S T : Obs e.State) : Experiment D where
  State := Fin m → e.State
  t := Append.lifted e.t (e.onSet u) (e.old (D.input i)) r
  q := Append.density e.q (e.onSet u) (e.old (D.input i)) r
  hq := Append.pos e.hq _ _ _
  f := fun f => e.f (f r)
  proj := e.proj.comp (Append.original e.hq (e.covers_all i hu c) r)
  M j := if j = i then message (copiesOf m S) (copiesOf m T) r else atIdx r (e.M j)
  local_on v hv := by
    let B := fun j => e.old (D.input j)
    have he : (Append.lifted e.t (e.onSet u) (B i) r).filter (fun f => e.f (f r) ∈ v) =
        Append.lifted (e.onSet v) (e.onSet u) (B i) r := by
      ext f
      simp only [mem_filter,Append.mem,onSet]
      tauto
    rw [he]
    exact local_update e.hq (Append.pos e.hq _ _ _)
      (Append.original e.hq (e.covers i hu c) r) e.M B (e.old D.full)
      (e.local_on v hv) i _ (fun j => pull_mono e.f (D.reads j))
      (fun A => Append.independent_old e.hq (e.covers i hu c) (reads_of_le _ le_rfl) r S T A)

theorem prior (i : ι) (u : Finset Ω) (hu : u ⊆ D.s) (c : Append.Covers D.s u (D.input i))
    (r : Fin m) (S T : Obs e.State) (v : Finset Ω) :
    let a := e.add i u hu c r S T
    Maps a.q (a.onSet v) e.q (e.onSet v) (fun f => f r) := by
  let B := e.old (D.input i)
  have he : (e.add i u hu c r S T).onSet v =
      Append.lifted (e.onSet v) (e.onSet u) B r := by
    change (Append.lifted e.t (e.onSet u) B r).filter (fun f => e.f (f r) ∈ v) = _
    ext f
    simp only [mem_filter,Append.mem,onSet]
    tauto
  dsimp only
  rw [he]
  exact Append.original e.hq (e.covers i hu c) r

theorem selected (i : ι) (u : Finset Ω) (hu : u ⊆ D.s) (c : Append.Covers D.s u (D.input i))
    (r : Fin m) (S T : Obs e.State) (A B : Obs (Fin m → e.State)) :
    ((e.add i u hu c r S T).law u).C A B =
    (model e.hq (e.onSet u) (e.old (D.input i)) r).C A B := by
  have he : (e.add i u hu c r S T).onSet u =
      Append.lifted (e.onSet u) (e.onSet u) (e.old (D.input i)) r := by
    change (Append.lifted e.t (e.onSet u) (e.old (D.input i)) r).filter
      (fun f => e.f (f r) ∈ u) = _
    ext f
    simp only [mem_filter,Append.mem,onSet]
    tauto
  rw [law,he]
  exact Append.conditional_law .. 

end Experiment
end Secrets
