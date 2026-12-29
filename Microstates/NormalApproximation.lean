import CStarAbsorption.NormalGNSIsomorphism
import Microstates.WordApproximation

namespace Microstates.NormalApproximation
open CStarAbsorption Filter WordApproximation
open scoped Topology ComplexOrder
variable {I : Type*} [Finite I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem from_aap (V : VonNeumannAlgebra H) (σ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => σ.positiveMap (T m)) atTop (𝓝 (σ.positiveMap S)))
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState σ))]
    (P Q : VonNeumannAlgebra H) (hQP : Q ≤ P)
    (ha : RelativeTracialAAP σ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
    (θ : V.toStarSubalgebra ≃⋆ₐ[ℂ] V.toStarSubalgebra)
    (ht : ∀ a, σ.positiveMap (θ a) = σ.positiveMap a)
    (hb : Set.EqOn θ id (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
    (x : I → P.toStarSubalgebra.comap V.toStarSubalgebra.subtype) (y : I → V.toStarSubalgebra)
    {ε : ℝ} (he : 0 < ε)
    (hm : ∀ i, ‖traceHilbertInclusion (faithfulTraceOfState σ) (θ (x i) - y i)‖ ≤ 3 * (ε/4)) :
    ∃ φ : (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ≃⋆ₐ[ℂ] V.toStarSubalgebra,
      (∀ a, σ.positiveMap (φ a) = σ.positiveMap a.val) ∧
      (∀ a : P.toStarSubalgebra.comap V.toStarSubalgebra.subtype, a.val ∈ Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype → φ a = a.val) ∧
      ∀ i, ‖traceHilbertInclusion (faithfulTraceOfState σ) (φ (x i) - y i)‖ < ε :=
  compose σ _ _ ((normalTracialAAP_iff_nearbyIsomorphisms_of_separable_traceHilbert
    V σ hnormal P Q hQP).mp ha) θ ht hb x y he hm

end Microstates.NormalApproximation
