import Microstates.JointAAP
import Microstates.RegularBase
import Microstates.FiniteBase
import CStarAbsorption.NormalGNSIsomorphism

namespace Microstates.JointBase
open LocalWords NielsenShear StageModel CStarAbsorption Complementation CanonicalTrace RegularBase
open scoped ComplexOrder
noncomputable section

theorem count : Countable (Joint G) := by
  letI : Countable (FreeGroup (Labels family)) := by unfold FreeGroup; infer_instance
  letI : Countable G := Function.Injective.countable SemidirectProduct.equivProd.injective
  letI : Countable (FreeGroup (Fin 3)) := by unfold FreeGroup; infer_instance
  letI : Countable (FreeMonoid (G ⊕ FreeGroup (Fin 3))) := by unfold FreeMonoid; infer_instance
  unfold Joint Monoid.Coprod Con.Quotient
  infer_instance

variable {D L I : Type*} [Group D] [Group L] [Group I]
local notation "V" => groupVonNeumannAlgebra D
local instance : IsClosed ((V).toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed V
local instance : StarOrderedRing (V).toStarSubalgebra := vonNeumannStarOrderedRing V

theorem nearby [Countable D] (v : L →* unitary (V).toStarSubalgebra) (f : I →* L)
    (ha : RelativeTracialAAP (state D) (part v) (part (v.comp f))) :
    RelativeTracialIsomorphismApprox (state D) (part v) (part (v.comp f)) := by
  letI := RegularBase.separableSpace D
  exact (normalTracialAAP_iff_nearbyIsomorphisms_of_separable_traceHilbert
    V (state D) (CanonicalTrace.normal D) _ _ (RegularBase.mono v f)).mp ha

end
end Microstates.JointBase
