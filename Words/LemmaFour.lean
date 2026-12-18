module

public import Words.Exchange

@[expose] public section

/-! Lemma 4. The message is explicitly the other m-1 draws. There is
no hypothesis on the existence, symmetry or independence of the sampler. -/
noncomputable section
namespace Secrets
open Conditional Shannon Finset
open scoped Classical

variable {Ω : Type} {W : Words} {m : ℕ} {p : Ω → ℝ} {ε B d η : ℝ}

def Universal (W : Words) (ε B : ℝ) :=
  ∀ {Ξ : Type} (q : Ξ → ℝ) (hq : ∀ i, 0 < q i) (t : Finset Ξ),
    GapBound W (finite hq t) ε B

set_option maxHeartbeats 600000 in
theorem lemma_four (hp : ∀ i, 0 < p i) (s : Finset Ω) (r : Fin m)
    (Y : W.Party → Obs Ω) (K S T : Obs Ω)
    (hd : 0 ≤ d) (hη : 0 ≤ η) (he : 0 ≤ ε) (hb : 0 < B)
    (ih : Universal W ε B)
    (h : (finite hp s).Budget Y K d) (ht : Leakage (finite hp s) Y K T η) :
    let E := model hp s (vec Y ⊔ K) r
    let M := message (copiesOf m S) (copiesOf m T) r
    (avg fun q => E.C (atIdx r S) (M ⊔ atIdx r (splitView Y K T (W.word q)ᶜ))) ≤
      (avg fun q => (finite hp s).C S (splitView Y K T (W.word q))) +
        ε*((finite hp s).C S K + (d/m+η)/B) ∧
    (avg fun q => E.I M (atIdx r (vec Y)) (atIdx r (joinOn Y (W.word q)ᶜ ⊔ K))) ≤
      m*((finite hp s).C S K + Fintype.card W.I*η) := by
  let R := vec Y ⊔ K
  let E := model hp s R r
  let M := message (copiesOf m S) (copiesOf m T) r
  have em := marginal hp s R r r
  have pr (A B : Obs Ω) : E.C (atIdx r A) (atIdx r B) = (finite hp s).C A B :=
    em.projected hp (pos hp s R r) A B
  have pi' (A B C : Obs Ω) : E.I (atIdx r A) (atIdx r B) (atIdx r C) = (finite hp s).I A B C :=
    em.projected_I hp (pos hp s R r) A B C
  have h' : E.Budget (published Y r) (atIdx r K) d := by
    intro i
    rw [pub_join,show published Y r i = atIdx r (Y i) from rfl, pi']
    exact h i
  have ht' : Leakage E (published Y r) (atIdx r K) (copiesOf m T r) η := by
    intro i L hi
    rw [pub_join]
    exact (pi' (Y i) T (joinOn Y L ⊔ K)).trans_le (ht i L hi)
  have ih' : GapBound W E ε B := ih _ (pos hp s R r) _
  have aux := conditional_sampling hd hη he hb ih' (law hp s r Y K S T) h' ht'
  have e (L : Finset W.Party) :
      splitView (published Y r) (atIdx r K) (copiesOf m T r) L =
      atIdx r (splitView Y K T L) := by rw [splitView,pub_join]; rfl
  have e' (L : Finset W.Party) :
      joinOn (published Y r) L ⊔ atIdx r K = atIdx r (joinOn Y L ⊔ K) := by rw [pub_join]; rfl
  have ev : vec (published Y r) = atIdx r (vec Y) := pub_join .. 
  have es : copiesOf m S r = atIdx r S := rfl
  simp only [e,e',ev,es,pr] at aux
  exact aux

end Secrets
