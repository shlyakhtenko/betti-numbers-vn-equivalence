import Microstates.RegularMoments
import Microstates.UltraModels
import Microstates.DimensionLower
import Microstates.MinimalTrace
import Complementation.Operator.RegularTrace

namespace Microstates.GroupTower
open Filter Topology MatrixTower MicrostateProfile QuotientLift CartesianTuple
open Complementation CutColumn
open scoped ProductOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
variable {A R U G : Type} [Group G] [DecidableEq G]
    [CStarAlgebra A] [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R]
    {τ : R →ₚ[ℂ] ℂ} {m : ℕ} (φ : A →ₗ[ℂ] ℂ) (u : G →* A)
    (inv : ∀ g, star (u g) = u g⁻¹)
    (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)
    (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (q : Seq R →⋆ₐ[ℂ] U) (hq : Function.Surjective q)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (q z))))

include inv reg D ht hq hu in
theorem character (v : G →* U) (hv : ∀ g, star (v g) = v g⁻¹)
    (hσ : ∀ g, σ (v g) = if g = 1 then 1 else 0) (z : Fin m → G) :
    Approximable φ (tuple (fun i => u (z i))) (Jung.cutoff (tuple (fun i => u (z i)))) := by
  refine UltraModels.at_cutoff D ht f q hq σ hu (tuple (fun i => v (z i))) (symmetric _) ?_ ?_
  · intro i
    exact (RegularMoments.bounded v z hv i).trans
      (le_trans (by norm_num : (1 : ℝ) ≤ 16) (Jung.cutoff_ge _))
  exact RegularMoments.law φ σ u v z inv hv (fun g => (hσ g).trans (reg g).symm)

include inv reg D ht hq hu in
theorem generators (π : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] U)
    (hp : ∀ a, σ (π a) = groupVectorFunctional a.val)
    (r : FreeGroup (Fin m) →* G) :
    Approximable φ (DimensionLower.X u r) (Jung.cutoff (DimensionLower.X u r)) := by
  let v : G →* U := {
    toFun := fun g => π (unit g)
    map_one' := by rw [show unit (1 : G) = 1 from Subtype.ext leftRegularOperator_one, map_one]
    map_mul' := fun g h => by rw [← CutPair.mul, map_mul] }
  refine character φ u inv reg D ht f q hq σ hu v ?_ ?_ (DimensionLower.generatorsOf r)
  · intro g
    change star (π (unit g)) = π (unit g⁻¹)
    rw [← map_star, CutPair.inv]
  · intro g
    exact (hp (unit g)).trans (groupVectorFunctional_regular g)

end
end Microstates.GroupTower
