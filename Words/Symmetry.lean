module

public import Words.Assemble

@[expose] public section

/-! A relabeling of a finite experiment which permutes one seed while
leaving a view fixed proves both uniformity and independence. -/
noncomputable section
namespace Secrets
open Shannon Finset
open scoped Classical

variable {Ω α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {p : Ω → ℝ} {s : Finset Ω} {f : Ω → α} {A : Obs Ω}

structure Symmetry (p : Ω → ℝ) (s : Finset Ω) (f : Ω → α) (A : Obs Ω) where
  act : Equiv.Perm α → Equiv.Perm Ω
  stable : ∀ σ x, act σ x ∈ s ↔ x ∈ s
  preserve : ∀ σ x, p (act σ x) = p x
  rotate : ∀ σ x, f (act σ x) = σ (f x)
  fixed : ∀ σ x, same A x (act σ x)

namespace Symmetry
variable (h : Symmetry p s f A)
include h

theorem equal (t : Finset Ω) (ht : ∀ σ x, h.act σ x ∈ t ↔ x ∈ t) (b : α) :
    (∑ x ∈ t with f x = b, p x) = (∑ x ∈ t,p x) / Fintype.card α := by
  have he (a : α) : (∑ x ∈ t with f x = a,p x) = ∑ x ∈ t with f x = b,p x := by
    let e := h.act (Equiv.swap a b)
    have h1 (x) : e x ∈ t.filter (fun y => f y = b) ↔ x ∈ t.filter (fun y => f y = a) := by
      simp only [mem_filter,e,ht,h.rotate]
      exact and_congr_right (fun _ => by rw [← Equiv.eq_symm_apply]; simp)
    exact sum_bij' (fun x _ => e x) (fun x _ => e.symm x)
      (fun x hx => (h1 x).mpr hx)
      (fun x hx => (h1 _).mp (by simpa using hx)) (fun _ _ => e.symm_apply_apply _)
      (fun _ _ => e.apply_symm_apply _) (fun _ _ => (h.preserve _ _).symm)
  have he' := sum_fiberwise t f p
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at he'
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (eq_div_iff hc.ne').mpr (by rw [mul_comm]; exact he')

theorem fair (hp : ∀ i, 0 < p i) (hs : s.Nonempty) : Fair p s f := by
  intro b
  rw [h.equal s h.stable b]
  have ht := total_pos hp hs.choose_spec
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem independent (hp : ∀ i, 0 < p i) : (finite hp s).I A (observe f) ⊥ = 0 := by
  apply independence_of_factor hp
  intro x hx
  have hu : ∀ σ y, h.act σ y ∈ cell s A x ↔ y ∈ cell s A x := by
    intro σ y
    simp only [cell,mem_filter,h.stable]
    exact and_congr_right (fun _ => ⟨fun e => same_trans e (same_symm (h.fixed _ _)),
      fun e => same_trans e (h.fixed _ _)⟩)
  have e (u : Finset Ω) : cell u (observe f) x = u.filter (fun y => f y = f x) := by
    ext; simp [cell,eq_comm]
  rw [sup_comm]
  unfold mass
  rw [cell_sup,e,e,h.equal _ hu,h.equal _ h.stable]
  have ht := total_pos hp hx
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

end Symmetry
end Secrets
