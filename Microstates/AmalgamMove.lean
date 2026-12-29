import Microstates.RegularExtension
import Microstates.CopyDensity

namespace Microstates.AmalgamMove
open Complementation CStarAbsorption StageIdentification CanonicalTrace WordAAP CopyDensity
open scoped ComplexOrder
noncomputable section
variable {G F K B : Type} [Group G] [Group F] [Group K] [Group B]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 1500000 in
theorem realize (j : F →* G) (inj : Function.Injective j)
    (f : B →* F) (k : B →* K) (e : Iso K F)
    (fix : ∀ d, e.e (regular K (k d)).val = (regular F (f d)).val) :
    ∃ u : K →* unitary (Alg G),
      (∀ d, regular G (j (f d)) = u (k d)) ∧
      (∀ x, x ≠ 1 → (state G).positiveMap (u x).val = 0) ∧
      denseIn (state G) ((regular G).comp j) (Set.range fun x => (u x).val) ∧
      denseIn (state G) u (Set.range fun x => (regular G (j x)).val) ∧
      ∃ θ : Alg F →⋆ₐ[ℂ] Alg G,
        (∀ a, (state G).positiveMap (θ a) = groupVectorFunctional a.val) ∧
        (∀ y, θ (regular F y).val = (regular G (j y)).val) ∧
        ∀ x, (u x).val = θ (e.e (regular K x).val) := by
  obtain ⟨θ,_,ht,hg⟩ := SubgroupCopy.embedding j inj
  let ψ := θ.comp (RegularExtension.asHom e.e)
  have tr (a) : (state G).positiveMap (ψ a) = groupVectorFunctional a.val :=
    (ht _).trans (e.trace a)
  have tr' (a) : (state G).positiveMap (θ a) = groupVectorFunctional a.val := ht a
  refine ⟨units ψ,?_,CopyDensity.character _ _ tr,?_,CopyDensity.total _ _ tr ?_,?_⟩
  · intro d
    apply Subtype.ext
    change (regular G (j (f d))).val = θ (e.e (regular K (k d)).val)
    rw [fix,hg]
  · have eq : (regular G).comp j = units θ := by
      apply MonoidHom.ext
      exact fun g => Subtype.ext (hg g).symm
    rw [eq]
    apply CopyDensity.total _ _ tr'
    rintro _ ⟨x,rfl⟩
    exact ⟨e.e (regular K x).val,rfl⟩
  · rintro _ ⟨y,rfl⟩
    refine ⟨e.e.symm (regular F y).val,?_⟩
    change θ (e.e (e.e.symm (regular F y).val)) = _
    rw [StarAlgEquiv.apply_symm_apply,hg]
  · exact ⟨θ,tr',hg,fun _ => rfl⟩

set_option maxHeartbeats 1500000 in
theorem move (j : F →* G) (inj : Function.Injective j)
    (f : B →* F) (k : B →* K) (e : Iso K F)
    (fix : ∀ d, e.e (regular K (k d)).val = (regular F (f d)).val) :
    ∃ u : K →* unitary (Alg G),
      (∀ d, regular G (j (f d)) = u (k d)) ∧
      (∀ x, x ≠ 1 → (state G).positiveMap (u x).val = 0) ∧
      denseIn (state G) ((regular G).comp j) (Set.range fun x => (u x).val) ∧
      denseIn (state G) u (Set.range fun x => (regular G (j x)).val) ∧
      ∀ x y, ThreeSteps.gap (state G) (u x).val (regular G (j y)).val =
        dist (StageDensity.column (e.e (regular K x).val)) (groupDelta y) := by
  obtain ⟨u,ha,hb,hc,hd,θ,tr',hg,hu⟩ := realize j inj f k e fix
  refine ⟨u,ha,hb,hc,hd,?_⟩
  intro x y
  rw [hu,← hg,← StageDensity.on_group y]
  exact CopyDensity.gap_eq (state G) θ tr' _ _

end
end Microstates.AmalgamMove
