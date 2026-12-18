module

public import Words.Outside

@[expose] public section

/-! Exchange one normalized block with an independent uniform block.
The exchange preserves the chosen-letter event exactly. -/
noncomputable section
namespace Secrets.Trial
open Finset Block Shannon
open scoped Classical
variable {W : Words} {l : ℕ} (e : Bits l ≃ Slot W.A)

def redraw (i : W.Party) (j : W.I) (c : Draw W l) (y : Coins W.A l) : Draw W l :=
  (c.1,c.2.1,c.2.2.1,fun k =>
    if k = (i.1,j) then (reindex e i.2 (W.get (anti i.1 c) j)).symm y else c.2.2.2 k)

lemma redraw_other (i : W.Party) (j : W.I) (c : Draw W l) (y : Coins W.A l) :
    Other i.1 c (redraw e i j c y) := by
  refine ⟨rfl,?_,fun _ _ => rfl⟩
  intro k hk
  refine Prod.ext ?_ ?_
  · rfl
  change raw k c = raw k (redraw e i j c y)
  funext b
  simp [raw,redraw,hk]

def edit (v : Table W l) (j : W.I) (y : Coins W.A l) : Table W l :=
  fun k => if k = j then y else v k

lemma redraw_view (i : W.Party) (j : W.I) (c : Draw W l) (y : Coins W.A l) :
    view e i (redraw e i j c y) = edit (view e i c) j y := by
  funext k
  by_cases h : k = j
  · subst k
    simp [view,redraw,edit,raw,anti]
  · simp [view,redraw,edit,raw,anti,h]

def trade (i : W.Party) (j : W.I) (x : Draw W l × Coins W.A l) :=
  (redraw e i j x.1 x.2, view e i x.1 j)

lemma trade_twice (i : W.Party) (j : W.I) : Function.Involutive (trade e i j) := by
  rintro ⟨c,y⟩
  apply Prod.ext
  · change redraw e i j (redraw e i j c y) (view e i c j) = c
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext k
    by_cases h : k = (i.1,j)
    · subst k
      simp [redraw,view,anti,raw]
    · simp [redraw,h]
  · change view e i (redraw e i j c y) j = y
    rw [redraw_view,edit,if_pos rfl]

lemma sum_redraw (i : W.Party) (j : W.I) (F : Draw W l → ℝ) :
    (∑ c ∈ Game.chosen i l, F c) =
      ∑ c ∈ Game.chosen i l, avg (fun y => F (redraw e i j c y)) := by
  let a := (trade_twice e i j).toPerm
  let f := fun x : Draw W l × Coins W.A l => F x.1
  have hh : ∑ x ∈ Game.chosen i l ×ˢ (univ : Finset (Coins W.A l)), f (a x) =
      ∑ x ∈ Game.chosen i l ×ˢ (univ : Finset (Coins W.A l)), f x := by
    have st (x : Draw W l × Coins W.A l) (hx : x.1 ∈ Game.chosen i l) :
        (a x).1 ∈ Game.chosen i l := by
      simp only [Game.chosen,inSet] at hx ⊢
      exact hx
    refine sum_bij' (fun x _ => a x) (fun x _ => a x) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx; exact mem_product.mpr ⟨st x (mem_product.mp hx).1,mem_univ _⟩
    · intro x hx; exact mem_product.mpr ⟨st x (mem_product.mp hx).1,mem_univ _⟩
    · intro x _; exact trade_twice e i j x
    · intro x _; exact trade_twice e i j x
  rw [sum_product,sum_product] at hh
  have he : (∑ c ∈ Game.chosen i l, avg (fun y => F (redraw e i j c y))) =
      ∑ c ∈ Game.chosen i l, avg (fun _ : Coins W.A l => F c) := by
    simp only [avg,← sum_div]
    exact congrArg (· / (Fintype.card (Coins W.A l):ℝ)) hh
  simpa only [avg_const] using he.symm

lemma regroup {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (F : α × β × γ → ℝ) :
    avg F = avg (fun b => avg (fun k : Fin (Fintype.card γ) =>
      avg fun a => F (a,b,(Fintype.equivFin γ).symm k))) := by
  rw [avg_prod]
  simp only [avg_prod]
  rw [avg_comm]
  apply congrArg avg
  funext b
  rw [avg_comm]
  exact (avg_equiv (Fintype.equivFin γ).symm (fun d => avg fun a => F (a,b,d))).symm

end Secrets.Trial
