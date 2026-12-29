import CStarAbsorption.ConcreteGNSConvergence
import CStarAbsorption.HeadAmplificationBicommutant

/-! GNS vacuum convergence to the actual von Neumann inclusion. -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem concreteGNS_canonical_vacuum_tendsto (G : Type) [Group G] {I : Type*}
    (l : Filter I) (φ : I → reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ n a, extensionState G (φ n a) = canonicalTrace G a)
    (hconv : ∀ a, Tendsto (fun n => φ n a) l (𝓝 (reducedInclusion G a)))
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    Tendsto (fun n => (concreteGNSUnitary G (φ n) (hφ n)).conjStarAlgEquiv T.val
      (vacuum G)) l (𝓝 ((groupVonNeumannInclusion G T).val (vacuum G))) := by
  rw [groupVonNeumannInclusion_vacuum]
  exact concreteGNS_spatial_vacuum_tendsto G l φ hφ hconv T.val

theorem concreteGNS_canonical_vacuum_norm_tendsto (G : Type) [Group G] {I : Type*}
    (l : Filter I) (φ : I → reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ n a, extensionState G (φ n a) = canonicalTrace G a)
    (hconv : ∀ a, Tendsto (fun n => φ n a) l (𝓝 (reducedInclusion G a)))
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    Tendsto (fun n => ‖((concreteGNSUnitary G (φ n) (hφ n)).conjStarAlgEquiv T.val -
      (groupVonNeumannInclusion G T).val) (vacuum G)‖) l (𝓝 0) := by
  simpa only [ContinuousLinearMap.sub_apply, sub_self, norm_zero] using
    ((concreteGNS_canonical_vacuum_tendsto G l φ hφ hconv T).sub_const
      ((groupVonNeumannInclusion G T).val (vacuum G))).norm

end CStarAbsorption
