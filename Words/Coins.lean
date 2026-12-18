module

public import Words.Program

@[expose] public section

noncomputable section
namespace Secrets
open Finset Shannon
open scoped Classical

variable {Ω Ξ ι : Type} [Fintype ι] {D : Dealer Ω ι}

def Fair {β : Type} [Fintype β] [DecidableEq β] (p : Ω → ℝ) (s : Finset Ω) (f : Ω → β) :=
  ∀ b, (∑ j ∈ s with f j = b, p j) / (∑ j ∈ s, p j) = 1 / Fintype.card β

lemma Shannon.Maps.total {p : Ω → ℝ} {q : Ξ → ℝ} {s : Finset Ω} {t : Finset Ξ} {f : Ξ → Ω}
    (h : Maps q t p s f) : ∑ i ∈ t, q i = ∑ i ∈ s, p i := by
  simpa using h.integral (fun _ => 1)

lemma Shannon.Maps.reweight {p : Ω → ℝ} {q : Ξ → ℝ} {s : Finset Ω} {t : Finset Ξ} {f : Ξ → Ω}
    (h : Maps q t p s f) {β : Type} [DecidableEq β] (g : Ω → β) (b : β) :
    ∑ i ∈ t with g (f i) = b, q i = ∑ i ∈ s with g i = b, p i := by
  simpa only [sum_filter,mul_ite,mul_zero,mul_one] using h.integral (fun i => if g i = b then 1 else 0)

lemma Fair.lift {p : Ω → ℝ} {q : Ξ → ℝ} {s : Finset Ω} {t : Finset Ξ} {f : Ξ → Ω}
    {β : Type} [Fintype β] [DecidableEq β] {g : Ω → β} (h : Fair p s g)
    (k : Maps q t p s f) : Fair q t (g ∘ f) := by
  intro b
  simp only [Function.comp_apply,k.reweight,k.total,h b]

lemma choose_bound {β : Type} (f : Ω → β) (Y : β → Obs Ω) {X : Obs Ω}
    (hf : observe f ≤ X) (h : ∀ i, Y i ≤ X) : chooseObs f Y ≤ X := by
  apply Setoid.le_def.mpr
  intro x y he
  exact ⟨same_anti hf he,same_anti (h _) he⟩

lemma obs_le {β : Type} {f : Ω → β} {X : Obs Ω} (h : ∀ a b, same X a b → f a = f b) :
    observe f ≤ X := Setoid.le_def.mpr fun {_ _} e => h _ _ e

lemma le_obs {X Y : Obs Ω} (h : ∀ a b, same Y a b → same X a b) : X ≤ Y :=
  Setoid.le_def.mpr fun {_ _} e => h _ _ e

lemma uniform_I {p : Ω → ℝ} (hp : ∀ i, 0 < p i) {s : Finset Ω}
    {β : Type} [Fintype β] [DecidableEq β] (f : Ω → β)
    (X Y : Obs Ω) (A : β → Obs Ω)
    (h : ∀ b, (finite hp s).I (X ⊔ (Y ⊔ A b)) (observe f) ⊥ = 0)
    (hu : Fair p s f) :
    (finite hp s).I X Y (chooseObs f A) =
      avg (fun b => (finite hp s).I X Y (A b)) := by
  have e : Y ⊔ chooseObs f A = chooseObs f (fun b => Y ⊔ A b) := by
    apply Setoid.ext
    intro x y
    change same (Y ⊔ chooseObs f A) x y ↔ same (chooseObs f (fun b => Y ⊔ A b)) x y
    simp only [same_sup,same_choose]
    tauto
  simp only [Entropy.I,avg_sub]
  rw [e,uniform_selection hp _ _ _ (fun b => indep_sub (h b) (sup_le_sup le_rfl le_sup_right)
    le_rfl) hu,uniform_selection hp _ _ _ h hu]

namespace Experiment
variable (e : Experiment D) {β : Type}

theorem independent {v : Finset Ω} (hv : v ⊆ D.s) (s : Finset ι) (A X : Obs Ω)
    (ha : A ≤ D.full) (hx : X ≤ D.full) (inputs : ∀ j ∈ s, D.input j ≤ A)
    (h : (finite D.hp v).I A X ⊥ = 0) :
    (e.law v).I (joinOn e.M s ⊔ e.old A) (e.old X) ⊥ = 0 := by
  have hm := (e.proj.restrict v hv).projected_I D.hp e.hq A X ⊥
  have he : (e.law v).I (e.old A) (e.old X) ⊥ = 0 := hm.trans h
  have hloc : Local (e.law v) e.M (fun j => e.old (D.input j)) (e.old D.full) :=
    e.local_on v hv
  rw [Entropy.I_chain,sup_bot_eq,he,add_zero]
  exact hloc.simulate s (pull_mono _ ha) (pull_mono _ hx) (fun j hj => pull_mono _ (inputs j hj))

lemma request_le (b : Query Ω ι) (A : Obs Ω) (s : Finset ι)
    (side : b.side ≤ A) (use : observe b.use ≤ A) (hu : ∀ x, b.use x ⊆ s) :
    e.request b ≤ joinOn e.M s ⊔ e.old A := by
  apply le_obs
  intro x y h
  obtain ⟨hm,ha⟩ := (same_sup ..).mp h
  rw [request,same_sup,same_choose]
  exact ⟨same_anti (pull_mono _ side) ha,same_anti (pull_mono _ use) ha,
    same_anti (join_mono (hu _)) hm⟩

lemma same_request (b : Query Ω ι) (x y : e.State) :
    same (e.request b) x y ↔ same b.side (e.f x) (e.f y) ∧
      b.use (e.f x) = b.use (e.f y) ∧ ∀ j ∈ b.use (e.f x), same (e.M j) x y := by
  simp only [request,old,same_sup,same_choose,same_pull,Function.comp_apply,same_join]

end Experiment
end Secrets
