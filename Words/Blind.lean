module

public import Words.Dealer

@[expose] public section

/-! The two independent tests used at a row. Both relabelings preserve
the earlier rows, the query, and the input to the current sampler. -/
noncomputable section
namespace Secrets.Trial.Game
open Finset Block Shannon
open scoped Classical

variable {W : Words} {l : ℕ} {Ω : Type} (g : Game W l Ω)

def context (i : W.Party) : Obs (State W l Ω) :=
  observe fun x => (x.2, outer x.1, history (rank W i.1) x.1, view g.e i x.1,
    later g.e (rank W i.1 + 1) x.1)

lemma ctx (i : W.Party) (x y : State W l Ω) :
    same (g.context i) x y ↔
      x.2 = y.2 ∧ outer x.1 = outer y.1 ∧
        history (rank W i.1) x.1 = history (rank W i.1) y.1 ∧
        view g.e i x.1 = view g.e i y.1 ∧
        later g.e (rank W i.1 + 1) x.1 = later g.e (rank W i.1 + 1) y.1 := by
  simp only [context,same_observe,Prod.mk.injEq]

lemma input_eq (i : W.Party) {x y : State W l Ω} (h : x.2 = y.2)
    (hp : history (rank W i.1) x.1 = history (rank W i.1) y.1)
    (hv : view g.e i x.1 = view g.e i y.1) :
    same (g.In i) x y := by
  rw [In,same_sup,same_vec,g.same_K]
  refine ⟨fun j => (g.same_Y i j hv).mpr ?_,hp,hv,?_,?_⟩
  · rw [h]; exact same_self ..
  · intro j _; rw [h]; exact same_self ..
  · rw [h]; exact same_self ..

def sym (i : W.Party) (f : Draw W l → W.Seed)
    (op : Equiv.Perm W.Seed → Equiv.Perm (Draw W l))
    (other : ∀ σ c, Other i.1 c (op σ c))
    (hv : ∀ σ c, view g.e i (op σ c) = view g.e i c)
    (rot : ∀ σ c, f (op σ c) = σ (f c)) :
    Symmetry g.D.p (g.b.event i) (fun x => f x.1) (g.context i) where
  act σ := Equiv.prodCongr (op σ) (Equiv.refl _)
  stable σ x := by
    rw [g.dev,g.dev]
    exact and_congr Iff.rfl (by rw [show letter i.1
      ((Equiv.prodCongr (op σ) (Equiv.refl Ω)) x).1 = letter i.1 x.1 from
        (letters (other σ x.1).outer i.1).symm])
  preserve _ _ := rfl
  rotate σ x := rot σ x.1
  fixed σ x := by
    rw [g.ctx]
    have h := other σ x.1
    exact ⟨rfl,h.outer,h.prev,(hv σ x.1).symm,h.future g.e⟩

def blind (i : W.Party) (hi : (g.b.event i).Nonempty) (f : Draw W l → W.Seed)
    (op : Equiv.Perm W.Seed → Equiv.Perm (Draw W l))
    (other : ∀ σ c, Other i.1 c (op σ c))
    (hv : ∀ σ c, view g.e i (op σ c) = view g.e i c)
    (rot : ∀ σ c, f (op σ c) = σ (f c)) :
    g.b.Blind i (fun x => f x.1) where
  context := g.context i
  all := le_top
  coin := le_top
  secret := le_obs fun x y h => by
    change same g.S x.2 y.2
    rw [((g.ctx i x y).mp h).1]; exact same_self ..
  input := le_obs fun x y h => by
    obtain ⟨he,_,hp,hu,_⟩ := (g.ctx ..).mp h
    exact g.input_eq i he hp hu
  side := le_obs fun x y h => by
    obtain ⟨he,ho,hp,_,hl⟩ := (g.ctx ..).mp h
    apply (g.same_side _ _ x y).mpr
    rw [g.same_P]
    exact ⟨ho,⟨hp,fun _ _ => by rw [he]; exact same_self ..,by rw [he]; exact same_self ..⟩,
      hl,fun _ _ => by rw [he]; exact same_self ..⟩
  use := obs_le fun x y h => ear_eq ((g.ctx i x y).mp h).2.1 _
  past j hj := le_obs fun x y h => by
    obtain ⟨he,_,hp,_,_⟩ := (g.ctx ..).mp h
    exact g.input_eq j he (hist_mono hp (le_of_lt hj))
      (view_eq g.e (hist_iff.mp hp j.1 hj))
  independent := (g.sym i f op other hv rot).independent g.D.hp
  fair := (g.sym i f op other hv rot).fair g.D.hp hi

def blindQ (i : W.Party) (hi : (g.b.event i).Nonempty) :
    g.b.Blind i (fun x => inner i.1 x.1) :=
  g.blind i hi _ (rotateQ i.1) (otherQ i.1) (fun _ _ => rfl)
    (fun σ c => by simp [rotateQ,inner,rotate])

def blindV (i : W.Party) (hi : (g.b.event i).Nonempty) :
    g.b.Blind i (fun x => anti i.1 x.1) :=
  g.blind i hi _ (rotateV g.e i) (otherV g.e i) (switch_view g.e i) (switch_anti g.e i)

lemma same_all (n : ℕ) {x y : State W l Ω}
    (h : x.2 = y.2) (hr : ∀ i, rowCoins i x.1 = rowCoins i y.1) :
    same (vec g.D.input ⊔ (g.b.S ⊔ g.P n)) x y := by
  rw [same_sup,same_vec,same_sup,g.same_P]
  refine ⟨fun i => g.input_eq i h (hist_iff.mpr fun j _ => hr j) (view_eq g.e (hr _)),?_,
    hist_iff.mpr (fun j _ => hr j),?_,?_⟩
  · change same g.S x.2 y.2
    rw [h]; exact same_self ..
  · intro _ _; rw [h]; exact same_self ..
  · rw [h]; exact same_self ..

def symU (n : ℕ) :
    Symmetry g.D.p g.D.s (fun x => outer x.1) (vec g.D.input ⊔ (g.b.S ⊔ g.P n)) where
  act σ := Equiv.prodCongr (rotateU σ) (Equiv.refl _)
  stable σ x := by simp [D]
  preserve _ _ := rfl
  rotate _ _ := rfl
  fixed _ _ := g.same_all _ rfl (fun _ => rfl)

lemma covers (i : W.Party) (hi : (g.b.event i).Nonempty) :
    Append.Covers g.D.s (g.b.event i) (g.D.input i) := by
  obtain ⟨y,hy⟩ := hi
  intro x hx
  let c : Draw W l := (y.1.1,x.1.2)
  exact ⟨(c,x.2),(g.dev ..).mpr ⟨(mem_product.mp hx).2,((g.dev ..).mp hy).2⟩,
    g.input_eq i rfl rfl rfl⟩

end Secrets.Trial.Game
