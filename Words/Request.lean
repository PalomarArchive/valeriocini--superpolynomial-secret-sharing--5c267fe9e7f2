module

public import Words.Restriction

@[expose] public section

/-! A choice of earlier messages can be made from their inputs. This
removes all earlier messages from the leakage hypothesis of Lemma 4. -/
noncomputable section
namespace Secrets
open Finset Shannon
open scoped Classical

variable {Ω ι : Type} [Fintype ι] {D : Dealer Ω ι}

theorem Local.simulate_on {p : Ω → ℝ} (hp : ∀ i, 0 < p i) {s : Finset Ω}
    {M B : ι → Obs Ω} {P : Obs Ω} (h : Local (finite hp s) M B P)
    (u : Finset ι) {A X : Obs Ω} (ha : A ≤ P) (hx : X ≤ P)
    (hb : ∀ i, B i ≤ P) (read : Reads s (joinOn B u) A) :
    (finite hp s).I (joinOn M u) X A = 0 := by
  have hh := h.simulate u (sup_le (join_le fun i _ => hb i) ha)
    hx (fun i hi => le_sup_of_le_left (part_le hi))
  rw [Entropy.I,read.eq_C hp,sup_left_comm, (read.weaken (le_sup_right (a := X))).eq_C hp] at hh
  exact hh

structure Query (Ω ι : Type) where
  side : Obs Ω
  use : Ω → Finset ι

def Query.inputs (b : Query Ω ι) (D : Dealer Ω ι) :=
  b.side ⊔ chooseObs b.use (joinOn D.input)

namespace Experiment
variable (e : Experiment D)
def request (b : Query Ω ι) : Obs e.State :=
  e.old b.side ⊔ chooseObs (b.use ∘ e.f) (joinOn e.M)

lemma read_use (b : Query Ω ι) :
    observe (b.use ∘ e.f) ≤ e.old (b.inputs D) := by
  apply Setoid.le_def.mpr
  intro i j h
  change same (b.inputs D) (e.f i) (e.f j) at h
  exact ((same_choose ..).mp ((same_sup ..).mp h).2).1

lemma request_fresh (b : Query Ω ι) (v : Finset Ω) (hv : v ⊆ D.s)
    (X A : Obs Ω) (hA : A ≤ D.full) (hX : X ≤ D.full) (hb : b.inputs D ≤ A) :
    (e.law v).I (e.request b) (e.old X) (e.old A) = 0 := by
  have huse : observe (b.use ∘ e.f) ≤ e.old A :=
    (e.read_use b).trans (pull_mono _ hb)
  unfold law
  rw [split_I e.hq _ _ _ _ (reads_of_le _ huse)]
  apply sum_eq_zero
  intro u _
  let w := v.filter (fun x => b.use x = u)
  have hw : w ⊆ D.s := (filter_subset _ _).trans hv
  have he : ((e.onSet v).filter fun i => (b.use ∘ e.f) i = u) = e.onSet w := by
    ext x; simp [onSet,w,and_assoc]
  rw [he]
  have loc : Local (e.law w) e.M (fun j => e.old (D.input j)) (e.old D.full) := e.local_on w hw
  have hreq : Reads (e.onSet w) (e.request b) (joinOn e.M u ⊔ e.old A) := by
    intro i hi j hj h
    obtain ⟨hm,ha⟩ := (same_sup ..).mp h
    have e1 : (b.use ∘ e.f) i = u := (mem_filter.mp (mem_filter.mp hi).2).2
    have e2 : (b.use ∘ e.f) j = u := (mem_filter.mp (mem_filter.mp hj).2).2
    apply (same_sup ..).mpr
    refine ⟨same_anti (pull_mono _ (le_sup_left.trans hb)) ha,?_⟩
    rw [same_choose,e1,e2]
    exact ⟨rfl,hm⟩
  have hin : Reads (e.onSet w) (joinOn (fun j => e.old (D.input j)) u) (e.old A) := by
    intro i hi j _ h
    have e1 : b.use (e.f i) = u := (mem_filter.mp (mem_filter.mp hi).2).2
    have he' : same (b.inputs D) (e.f i) (e.f j) := same_anti hb h
    have hh := ((same_choose ..).mp ((same_sup ..).mp he').2).2
    rw [e1] at hh
    unfold old
    rw [← pull_join]
    exact hh
  have hsim := Local.simulate_on e.hq loc u (pull_mono _ hA) (pull_mono _ hX)
    (fun i => pull_mono _ (D.reads i)) hin
  rw [Entropy.I_comm]
  apply le_antisymm _ (Entropy.I_nonneg ..)
  apply (hreq.mono_I e.hq _ _).trans
  rw [Entropy.I_chain',sup_idem,Entropy.I_comm _ _ (joinOn e.M u)]
  simpa [Entropy.I,old] using hsim.le

theorem leakage (b : Query Ω ι) (v : Finset Ω) (hv : v ⊆ D.s)
    (K : Obs Ω) (Y : ι → Obs Ω) (η : ℝ)
    (hK : K ≤ D.full) (hY : ∀ i, Y i ≤ D.full) (hb : b.inputs D ≤ D.full)
    (hleak : Leakage (finite D.hp v) Y K (b.inputs D) η) :
    Leakage (e.law v) (e.old ∘ Y) (e.old K) (e.request b) η := by
  intro i L hi
  let A := joinOn Y L ⊔ K
  have hA : A ≤ D.full := sup_le (join_le fun j _ => hY j) hK
  have hh := e.request_fresh b v hv (Y i) (b.inputs D ⊔ A)
    (sup_le hb hA) (hY i) le_sup_left
  rw [Entropy.I_comm] at hh
  have hm := (e.proj.restrict v hv).projected_I D.hp e.hq (Y i) (b.inputs D) A
  change (e.law v).I (e.old (Y i)) (e.request b)
    (joinOn (fun j => pull e.f (Y j)) L ⊔ e.old K) ≤ η
  rw [← pull_join]
  exact (data_processing (e.law v) _ _ (e.old (b.inputs D)) (e.old A) hh).trans
    (hm.trans_le (hleak i L hi))

end Experiment
end Secrets
