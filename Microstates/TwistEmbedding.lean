import Microstates.TraceEmbedding
import Microstates.StageTests
import Microstates.Twist

namespace Microstates.TwistEmbedding
open CStarAbsorption Complementation CanonicalTrace
open scoped Classical ComplexOrder
noncomputable section
variable {A G : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) (u : G →* A) (V : G → A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem extend (hc : WickLimit.Complete τ) (adj : ∀ g, star (u g) = u g⁻¹)
    (hv : Twist.Law u V)
    (ht : ∀ g, τ.positiveMap (Twist.rep u V hv g) = if g = 1 then 1 else 0) :
    ∃ f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] A,
      Function.Injective f ∧ (∀ a, τ.positiveMap (f a) = groupVectorFunctional a.val) ∧
      (∀ g, f (regular G g).val = V g * u g) ∧
      ∀ g (y : A), ‖J (f (regular G g).val - u g - y * u g)‖ = ‖J (V g - 1 - y)‖ := by
  obtain ⟨f,inj,tr,gen,_⟩ := TraceEmbedding.extend τ _ hc (Twist.adjoint u adj V hv) ht
  refine ⟨f,inj,tr,gen,fun g y => ?_⟩
  have h : u g ∈ unitary A :=
    ⟨by rw [adj,← map_mul,inv_mul_cancel,map_one],by rw [adj,← map_mul,mul_inv_cancel,map_one]⟩
  have eq : f (regular G g).val = V g * u g := gen g
  rw [eq,show V g * u g - u g - y * u g = (V g - 1 - y) * u g by rw [sub_mul,sub_mul,one_mul]]
  exact StageTests.right τ ⟨u g,h⟩ _

end
end Microstates.TwistEmbedding
