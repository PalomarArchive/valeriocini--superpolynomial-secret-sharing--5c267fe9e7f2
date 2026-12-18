module

public import Words.Assemble
public import Words.Coupling
public import Words.Prefix

@[expose] public section

/-! A finite independent random seed and a finite weighted source.
Fixing the seed commutes with conditional entropy whenever the conditioning
observation includes the labels of the observations being inspected. -/
noncomputable section
namespace Secrets.Trial
open Shannon Finset
open scoped Classical
variable {C Ω I : Type}

def coin {α : Type*} (f : C → α) : Obs (C × Ω) := observe fun x => f x.1
def lift (A : Obs Ω) : Obs (C × Ω) := pull Prod.snd A
def atCoin (c : C) (A : Obs (C × Ω)) : Obs Ω := pull (Prod.mk c) A
def ask (X : I → Obs Ω) (f : C → I) : Obs (C × Ω) :=
  chooseObs (fun x => f x.1) (fun i => lift (X i))

def Regular (A : Obs (C × Ω)) :=
  ∀ c d x y, same A (c,x) (d,y) ↔ same A (c,x) (d,x) ∧ same A (c,x) (c,y)
def Labels (A B : Obs (C × Ω)) :=
  ∀ c d x, same B (c,x) (d,x) → same A (c,x) (d,x)

@[simp] lemma same_coin {α : Type*} (f : C → α) (x y : C × Ω) :
    same (coin f) x y ↔ f x.1 = f y.1 := Iff.rfl
@[simp] lemma same_lift (A : Obs Ω) (x y : C × Ω) :
    same (lift A) x y ↔ same A x.2 y.2 := Iff.rfl
@[simp] lemma same_ask (X : I → Obs Ω) (f : C → I) (x y) :
    same (ask X f) x y ↔ f x.1 = f y.1 ∧ same (X (f x.1)) x.2 y.2 := Iff.rfl

lemma reg_coin {α : Type*} (f : C → α) : Regular (Ω := Ω) (coin f) := by
  intro c d x y; simp
lemma reg_lift (A : Obs Ω) : Regular (C := C) (lift A) := by intro c d x y; simp
lemma reg_ask (X : I → Obs Ω) (f : C → I) : Regular (ask X f) := by intro c d x y; simp
lemma Regular.sup {A B : Obs (C × Ω)} (a : Regular A) (b : Regular B) :
    Regular (A ⊔ B) := by
  intro c d x y
  simp only [same_sup]
  rw [a c d x y,b c d x y]
  tauto
lemma Regular.join {X : I → Obs (C × Ω)} (u : Finset I) (h : ∀ i, Regular (X i)) :
    Regular (joinOn X u) := by
  intro c d x y
  simp only [same_join]
  exact ⟨fun g => ⟨fun i hi => ((h i _ _ _ _).mp (g i hi)).1,
    fun i hi => ((h i _ _ _ _).mp (g i hi)).2⟩,
    fun g i hi => (h i _ _ _ _).mpr ⟨g.1 i hi,g.2 i hi⟩⟩

lemma eq_obs {A B : Obs Ω} (h : ∀ i j, same A i j ↔ same B i j) : A = B :=
  le_antisymm (le_obs fun i j => (h i j).mpr) (le_obs fun i j => (h i j).mp)

@[simp] lemma fix_coin {α : Type*} (f : C → α) (c : C) :
    atCoin c (coin (Ω := Ω) f) = ⊥ := eq_obs fun _ _ => iff_of_true rfl trivial
@[simp] lemma fix_lift (A : Obs Ω) (c : C) : atCoin c (lift A) = A := rfl
@[simp] lemma fix_ask (X : I → Obs Ω) (f : C → I) (c : C) :
    atCoin c (ask X f) = X (f c) :=
  eq_obs fun _ _ => ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩
@[simp] lemma fix_sup (c : C) (A B : Obs (C × Ω)) :
    atCoin c (A ⊔ B) = atCoin c A ⊔ atCoin c B := rfl
lemma fix_join (c : C) (X : I → Obs (C × Ω)) (s : Finset I) :
    atCoin c (joinOn X s) = joinOn (fun i => atCoin c (X i)) s := pull_join ..

def sectionSet (t : Finset C) (A : Obs (C × Ω)) (c : C) (x : Ω) :=
  t.filter fun d => same A (c,x) (d,x)

lemma rect {A : Obs (C × Ω)} (h : Regular A) (t : Finset C) (s : Finset Ω) (c : C) (x : Ω) :
    cell (t ×ˢ s) A (c,x) = sectionSet t A c x ×ˢ cell s (atCoin c A) x := by
  ext ⟨d,y⟩
  simp only [cell,sectionSet,mem_filter,mem_product]
  simp only [atCoin,same_pull]
  rw [h c d x y]
  tauto

variable [Fintype C] [Nonempty C] {p : Ω → ℝ}
def weight (C : Type) [Fintype C] (p : Ω → ℝ) (x : C × Ω) := p x.2 / Fintype.card C
lemma pos (C : Type) [Fintype C] [Nonempty C] (hp : ∀ i, 0 < p i) :
    ∀ x, 0 < weight C p x := by
  intro x; unfold weight; have := Fintype.card_pos (α := C); exact div_pos (hp _) (by positivity)

omit [Nonempty C] in
lemma total (p : Ω → ℝ) (t : Finset C) (s : Finset Ω) :
    ∑ i ∈ t ×ˢ s, weight C p i =
      (t.card : ℝ) / Fintype.card C * ∑ i ∈ s, p i := by
  rw [sum_product]
  simp only [weight,← sum_div,sum_const,nsmul_eq_mul]
  ring

lemma proportion (hp : ∀ i, 0 < p i) (t : Finset C) {s : Finset Ω} (hs : s.Nonempty) :
    (∑ i ∈ t ×ˢ s, weight C p i) / (∑ i ∈ (univ : Finset C) ×ˢ s, weight C p i) =
    (t.card : ℝ) / Fintype.card C := by
  have ha := Fintype.card_pos (α := C)
  have hh := total_pos hp hs.choose_spec
  rw [total,total,card_univ,div_self (by positivity),one_mul,mul_div_cancel_right₀ _ hh.ne']

lemma point (hp : ∀ i, 0 < p i) {t : Finset C} {s : Finset Ω} {c : C} {x : Ω}
    (hc : c ∈ t) (hx : x ∈ s) {A B : Obs (C × Ω)}
    (ha : Regular A) (hb : Regular B) (h : Labels A B) :
    loss (weight C p) (t ×ˢ s) A B (c,x) =
    loss p s (atCoin c A) (atCoin c B) x / Fintype.card C := by
  have he : sectionSet t (A ⊔ B) c x = sectionSet t B c x := by
    ext d; simp only [sectionSet,mem_filter,same_sup]
    exact and_congr_right (fun _ => and_iff_right_of_imp (h c d x))
  have hs : (sectionSet t B c x).Nonempty := ⟨c,mem_filter.mpr ⟨hc,same_self ..⟩⟩
  have hm : 0 < ((sectionSet t B c x).card:ℝ) / Fintype.card C := by
    have := Fintype.card_pos (α := C)
    have h' := card_pos.mpr hs
    positivity
  unfold loss
  rw [mass, mass,rect hb,rect (ha.sup hb),he,total,total,fix_sup]
  erw [Real.log_mul hm.ne' (positive hp (atCoin c B) hx).ne',
    Real.log_mul hm.ne' (positive hp (atCoin c A ⊔ atCoin c B) hx).ne']
  unfold weight mass
  ring

lemma conditional (hp : ∀ i, 0 < p i) (t : Finset C) (s : Finset Ω)
    {A B : Obs (C × Ω)} (ha : Regular A) (hb : Regular B) (h : Labels A B) :
    (finite (pos C hp) (t ×ˢ s)).C A B =
    (∑ c ∈ t, (finite hp s).C (atCoin c A) (atCoin c B)) / Fintype.card C := by
  rw [C_eq,sum_product,sum_div]
  refine sum_congr rfl fun c hc => ?_
  rw [C_eq,sum_div]
  exact sum_congr rfl fun x hx => point hp hc hx ha hb h

lemma upper (hp : ∀ i, 0 < p i) (t : Finset C) (s : Finset Ω)
    {A B : Obs (C × Ω)} (ha : Regular A) (hb : Regular B) (h : Labels A B)
    (F : C → Obs Ω) (T : Obs (C × Ω)) (read : ∀ c, atCoin c T ≤ F c) :
    (finite (pos C hp) (t ×ˢ s)).I A T B ≤
    (∑ c ∈ t, (finite hp s).I (atCoin c A) (F c) (atCoin c B)) / Fintype.card C := by
  let G := coin (Ω := Ω) (fun c : C => c) ⊔ ask (fun x => x) F
  have ht : T ≤ G := by
    apply le_obs
    rintro ⟨c,x⟩ ⟨d,y⟩ hh
    have he : c = d := ((same_sup ..).mp hh).1
    subst d
    exact same_anti (read c) (((same_sup ..).mp hh).2).2
  apply (Entropy.I_mono _ A ht B).trans
  have hg : Regular G := (reg_coin _).sup (reg_ask _ _)
  rw [Entropy.I,conditional hp t s ha hb h,
    conditional hp t s ha (hg.sup hb) (fun c d x e => h c d x ((same_sup ..).mp e).2)]
  simp only [G,fix_sup,fix_coin,fix_ask,bot_sup_eq,Entropy.I,sum_sub_distrib,sub_div,le_refl]
end Secrets.Trial
