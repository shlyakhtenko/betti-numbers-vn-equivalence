import CStarAbsorption.HeadAmplificationAlgebra
import CStarAbsorption.PolynomialInclusion

/-! Compatibility of head amplification with the reduced group inclusion. -/
namespace CStarAbsorption
open Complementation

noncomputable def headAmplificationCLM (G : Type*) :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →L[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (headAmplificationHom G).toLinearMap.mkContinuous 1
    (fun T => by simpa only [one_mul] using headAmplification_norm_le T)

theorem headAmplification_polynomial {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    headAmplification (regularPolynomial G p) = listPolynomial G p := by
  change headAmplificationHom G (regularPolynomial G p) = _
  simp only [regularPolynomial, listPolynomial, MonoidAlgebra.lift_apply, Finsupp.sum,
    map_sum, map_smul]
  change (∑ g ∈ p.support, p g • headAmplification (leftRegularOperator g)) =
    ∑ g ∈ p.support, p g • listLeft G g
  simp only [headAmplification_leftRegular]

theorem headAmplification_reduced {G : Type*} [Group G] (a : reducedGroupAlgebra G) :
    headAmplification a.val = reducedInclusionCLM G a := by
  refine (regularPolynomialInto_dense G).induction_on a ?_ ?_
  · exact isClosed_eq ((headAmplificationCLM G).continuous.comp continuous_subtype_val)
      (reducedInclusionCLM G).continuous
  · intro p
    rw [reducedInclusionCLM_polynomial]
    exact headAmplification_polynomial p

theorem headAmplification_reduced_norm {G : Type*} [Group G] (a : reducedGroupAlgebra G) :
    ‖headAmplification a.val‖ = ‖a‖ := by
  rw [headAmplification_reduced, reducedInclusionCLM_norm]

theorem headAmplification_reduced_inclusion {G : Type*} [Group G]
    (a : reducedGroupAlgebra G) :
    headAmplification a.val = (reducedInclusion G a).val :=
  headAmplification_reduced a

end CStarAbsorption
