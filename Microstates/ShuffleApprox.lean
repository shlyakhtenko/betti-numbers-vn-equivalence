import Microstates.ShuffleDensity
import Microstates.ShuffleExtension

namespace Microstates.ShuffleApprox
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  ShuffleDiagram ShuffleExtension Monoid.Coprod Filter StageTests ThreeSteps
open scoped ComplexOrder Classical
noncomputable section
variable {B P Q G : Type} [Group B] [Group P] [Group Q] [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 5500000

theorem finite [Fintype B] [Countable P] [Countable Q]
    (m : Diagram B P Q G)
    (ha : Function.Injective m.a) (hb : Function.Injective m.b)
    (hp : Function.Injective m.p) (hq : Function.Injective m.q)
    (u : Iso (T B) P) (v : Iso (T B) Q)
    (hu : Fixed m.a u) (hv : Fixed m.b v)
    (E : Set (Q →₀ ℂ)) (hE : E.Finite) {δ : ℝ} (hd : 0 < δ) :
    ∃ ψ : Iso Q G,
      (∀ b, ψ.e (regular Q (m.b b)).val = (regular G (m.q (m.b b))).val) ∧
      ∀ x ∈ E, gap (state G) (eval (rep ψ) x) (eval ((regular G).comp m.q) x) < δ := by
  choose p θ tr hg hs using extendSide m ha hb hp hq u v hu hv
  have agree (x : T B) : ∀ᶠ n in atTop,
      (p n).e (regular (T B) x).val = θ n (v.e (regular (T B) x).val) := by
    filter_upwards [ShuffleDiagram.old x] with n h
    exact (congrArg (fun z => (p n).e (regular (T B) z).val) h).symm.trans (hs n x)
  have test_eq (n : ℕ) (x : Q →₀ ℂ) :
      θ n (test Q x) = eval ((regular G).comp m.q) x := by
    simp only [test,eval,Finsupp.sum,map_sum,map_smul,hg,MonoidHom.comp_apply]
  letI := hE.fintype
  have H : ∀ᶠ n in atTop, ∀ x : E,
      gap (state G) ((update (p n) v).e (test Q x.val)) (θ n (test Q x.val)) < δ :=
    eventually_all.mpr fun x => ShuffleDensity.approx p v θ tr agree _ hd
  obtain ⟨n,hn⟩ := H.exists
  refine ⟨update (p n) v,?_,?_⟩
  · intro b
    have a : (p n).e (regular (T B) (inl b)).val =
        θ n (v.e (regular (T B) (inl b)).val) := hs n (inl b)
    change (p n).e (v.e.symm (regular Q (m.b b)).val) = _
    rw [← hv b,StarAlgEquiv.symm_apply_apply,a,hv b,hg]
  · intro x hx
    have h := hn ⟨x,hx⟩
    change gap (state G) ((update (p n) v).e (test Q x)) (θ n (test Q x)) < δ at h
    rw [test_eq] at h
    rw [rep,StageDensity.evaluate]
    exact h

end
end Microstates.ShuffleApprox
