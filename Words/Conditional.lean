module

public import Words.Outside

@[expose] public section

noncomputable section
namespace Secrets.Trial.Game
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} {Ω : Type} (g : Game W l Ω)

lemma joined {P I : Type} [DecidableEq P] (X : P → Obs Ω) (f : I → P) (u : Finset I) :
    joinOn X (u.image f) = joinOn (X ∘ f) u := by simp [joinOn,Finset.sup_image]

def dataSet (i : W.Party) (L : Finset W.Party) (c : Draw W l) :=
  L.image (index i.1 (view g.e i c)) ∪ known g.e i c

def given (i : W.Party) (L : Finset W.Party) := joinOn (g.Y i) L ⊔ g.K i

lemma fixGiven (i : W.Party) (L : Finset W.Party) (c : Draw W l) :
    atCoin c (g.given i L) = joinOn g.X (g.dataSet i L c) ⊔ g.J := by
  simp only [given,fix_sup,fix_join,fixY,fixK,dataSet,join_union,joined,sup_assoc]
  rfl

lemma regY (i j : W.Party) : Regular (g.Y i j) := reg_ask _ _

lemma labels (i j : W.Party) : Labels (g.Y i j) (g.K i) := by
  intro c d x h
  exact (g.same_Y i j ((g.same_K ..).mp h).2.1).mpr (same_self ..)

lemma budget_event (i : W.Party) :
    (finite g.D.hp (g.b.event i)).Budget (g.b.Y i) (g.b.K i) (g.b.size i*g.d) := by
  intro j
  suffices hh : ∀ L : Finset W.Party, j ∉ L →
      (finite (pos _ g.hp) (g.evt i)).I (g.Y i j) (joinOn (g.Y i) L) (g.K i) ≤ g.b.size i*g.d by
    have exc {α : Type} [Fintype α] (a : α) : a ∉ ({a}ᶜ : Finset α) := by simp
    exact hh _ (exc j)
  intro L hL
  rw [g.evt_eq,g.size,div_mul_eq_mul_div]
  refine (upper g.hp _ _ (g.regY i j) (g.regK i) (g.labels i j)
    (fun c => atCoin c (joinOn (g.Y i) L)) _ (fun _ => le_rfl)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun c _ => ?_
  simp only [fix_join,fixK,fixY]
  let f := index i.1 (view g.e i c)
  change g.E.I (g.X (f j)) (joinOn (g.X ∘ f) L) (joinOn g.X (known g.e i c) ⊔ g.J) ≤ _
  rw [← joined]
  apply g.E.single g.budget _ _ (index_out g.e i c j)
  intro h
  obtain ⟨k,hk,hkj⟩ := mem_image.mp h
  exact hL ((index_inj _ _ hkj) ▸ hk)

lemma prior_read (i : W.Party) (L : Finset W.Party) (c : Draw W l) :
    atCoin c ((g.T i).inputs g.D) ≤
      joinOn g.X (outside g.e (rank W i.1) c) ⊔ atCoin c (g.given i L) := by
  apply le_obs
  intro x y he
  rw [fixGiven,same_sup,same_join,same_sup,same_join] at he
  obtain ⟨ho,hd,hj⟩ := he
  have hp : ∀ j ∈ published g.e (rank W i.1) c, same (g.X j) x y :=
    fun j hj => hd _ (mem_union_right _ (mem_union_left _ hj))
  change same ((g.T i).inputs g.D) (c,x) (c,y)
  rw [Query.inputs,same_sup,same_choose,same_join]
  refine ⟨(g.same_side ..).mpr ⟨rfl,(g.same_P ..).mpr ⟨rfl,hp,hj⟩,
    rfl,fun _ h => ho _ (mem_union_right _ h)⟩,rfl,?_⟩
  intro p h
  change p ∈ earlier (rank W i.1) c at h
  change same (g.In p) (c,x) (c,y)
  rw [In,same_sup,same_vec,same_K]
  have hr := ((inSet ..).mp h).1
  refine ⟨fun b => (g.same_Y p b (x := (c,x)) (y := (c,y)) rfl).mpr ?_,rfl,rfl,
    fun _ ht => hp _ (pub_mono g.e c hr (known_in _ _ _ ht)),hj⟩
  exact (mem_union.mp (past_index g.e c p h b)).elim (ho _) (hp _)

def lossAt (i j : W.Party) (L : Finset W.Party) (c : Draw W l) :=
  g.E.I (g.X (index i.1 (view g.e i c) j))
    (joinOn g.X (outside g.e (rank W i.1) c)) (joinOn g.X (g.dataSet i L c) ⊔ g.J)

lemma leak_bound (i j : W.Party) (L : Finset W.Party) :
    (finite g.D.hp (g.b.event i)).I (g.Y i j) ((g.T i).inputs g.D) (g.given i L) ≤
      (∑ c ∈ chosen i l, g.lossAt i j L c) / Fintype.card (Draw W l) := by
  change (finite (pos _ g.hp) (g.evt i)).I _ _ _ ≤ _
  rw [g.evt_eq]
  have hr : Regular (g.given i L) := (Regular.join L (g.regY i)).sup (g.regK i)
  have hl : Labels (g.Y i j) (g.given i L) :=
    fun _ _ _ h => g.labels i j _ _ _ ((same_sup ..).mp h).2
  refine (upper g.hp _ _ (g.regY i j) hr hl _ _ (g.prior_read i L)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro c _
  rw [fixY,fixGiven,lossAt,Entropy.I,Entropy.I,sup_assoc,sup_idem]
  exact le_rfl

end Secrets.Trial.Game
