module

public import Words.Fixed
public import Words.Ends

@[expose] public section

/-! Claim 5 for the actual query. After fixing the other blocks, exchange
the marked position with each reserve position and telescope. -/
noncomputable section
namespace Secrets.Trial.Game
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} {Ω : Type} (g : Game W l Ω)

def part (i j : W.Party) (L : Finset W.Party) (c : Draw W l) (r : Bits l)
    (q : ℕ) (π : Perm W.A) :=
  g.E.I (g.X (zPos (i.1,j.1) (π (u j.2))))
    (joinOn g.X (outside g.e (rank W i.1) c))
    (joinOn g.X (selected g.e i j π r) ⊔
      (joinOn (g.X ∘ zPos (i.1,j.1)) (prefixSet (enumZ j.2) π q) ⊔
        (joinOn g.X (fixedSet g.e i j L c r π) ⊔ g.J)))

lemma part_eq (i j : W.Party) (L : Finset W.Party) (c : Draw W l) (r : Bits l)
    (a : W.A) (π : Perm W.A) :
    g.lossAt i j L (redraw g.e i j.1 c (π,r,a)) = g.part i j L c r (num a) π := by
  rw [lossAt,g.data_split,← (redraw_other g.e i j.1 c (π,r,a)).out g.e,redraw_view]
  simp only [part,index,edit,if_pos,join_union,sup_assoc,joined]

lemma disj_image' {P A : Type} {s : Finset P} (t : Finset A) (f : A → P)
    (h : ∀ a, f a ∉ s) : Disjoint s (t.image f) := by
  apply disjoint_left.mpr
  intro x hx ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  exact h a hx

lemma block_bound (i j : W.Party) (L : Finset W.Party) (hj : j ∉ L)
    (c : Draw W l) (r : Bits l) :
    avg (fun q : Fin (Fintype.card W.A) => avg (g.part i j L c r q)) ≤ g.η := by
  unfold η
  apply normalized_prefix Fintype.card_pos
  refine prefix_estimate g.E g.X g.J g.d g.hd g.budget (Fintype.card W.A)
    (length W l + 2*l) (u j.2) (enumZ j.2) (zPos (i.1,j.1))
    (fun q _ => enum_ne _ _ q) (enum_inj _)
    (fixedSet g.e i j L c r) (fun _ => extra g.e i j c)
    (fun π _ => joinOn g.X (selected g.e i j π r))
    (fun _ _ => joinOn g.X (outside g.e (rank W i.1) c))
    (fun π q _ => Prod.ext (fixed_eq g.e i j L hj c r π q) rfl)
    (fun _ => extra_size ..) (separate g.e i j L c r)
    (fun _ => disj_image' _ _ (extra_z g.e i j c)) ?_ ?_
  · intro π _ _
    exact join_mono fun _ h => mem_union_right _ (selected_sub g.e i j π r h)
  · intro π q _
    have h : joinOn g.X (outside g.e (rank W i.1) c) ≤ joinOn g.X (extra g.e i j c) :=
      join_mono (subset_union_left)
    rw [Entropy.I,sup_eq_right.mpr (le_sup_of_le_left h),sub_self]

lemma one_block (i j : W.Party) (L : Finset W.Party) (hj : j ∉ L) (c : Draw W l) :
    avg (fun y => g.lossAt i j L (redraw g.e i j.1 c y)) ≤ g.η := by
  rw [regroup]
  refine le_trans ?_ (avg_const (ι := Bits l) g.η).le
  apply avg_mono
  intro r
  simp only [part_eq,num,Equiv.apply_symm_apply]
  exact g.block_bound i j L hj c r

theorem claim_five (i : W.Party) :
    Leakage (finite g.D.hp (g.b.event i)) (g.b.Y i) (g.b.K i) ((g.b.T i).inputs g.D)
      (g.b.size i*g.η) := by
  intro j L hj
  apply (g.leak_bound i j L).trans
  rw [g.size,div_mul_eq_mul_div,sum_redraw g.e i j.1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun c _ => g.one_block i j L hj c

lemma nonneg : 0 ≤ g.η := by
  have hd := g.hd
  unfold η
  positivity

theorem prepared : g.Prepared := by
  intro i hi
  have h := (g.b.size_pos i hi).le
  exact ⟨g.covers i hi,mul_nonneg h g.hd,mul_nonneg h g.nonneg,g.budget_event i,g.claim_five i⟩

end Secrets.Trial.Game
