import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Algebra.Basic

/-! # Extending convergence on generators by algebra operations and norm closure -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {I B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [StarRing B] [StarModule ℂ B] [ContinuousStar B]

def asymptoticFixedSubalgebra (α : I → B →⋆ₐ[ℂ] B) (l : Filter I) : StarSubalgebra ℂ B where
  carrier := {a | Tendsto (fun i => α i a) l (𝓝 a)}
  algebraMap_mem' c := by simpa only [Set.mem_setOf_eq, AlgHomClass.commutes] using
    (tendsto_const_nhds : Tendsto (fun _ : I => algebraMap ℂ B c) l (𝓝 (algebraMap ℂ B c)))
  zero_mem' := by simpa only [Set.mem_setOf_eq, map_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : I => (0 : B)) l (𝓝 0))
  one_mem' := by simpa only [Set.mem_setOf_eq, map_one] using
    (tendsto_const_nhds : Tendsto (fun _ : I => (1 : B)) l (𝓝 1))
  add_mem' ha hb := by simpa only [Set.mem_setOf_eq, map_add] using ha.add hb
  mul_mem' ha hb := by simpa only [Set.mem_setOf_eq, map_mul] using ha.mul hb
  star_mem' ha := by simpa only [Set.mem_setOf_eq, map_star] using ha.star

theorem asymptoticFixedSubalgebra_isClosed (α : I → B →⋆ₐ[ℂ] B) (l : Filter I)
    (hα : ∀ i, Isometry (α i)) : IsClosed (asymptoticFixedSubalgebra α l : Set B) := by
  have he : Equicontinuous (fun i => (α i : B → B)) :=
    Metric.equicontinuous_of_continuity_modulus id tendsto_id _
      (fun x y i => (hα i).dist_eq x y |>.le)
  exact he.isClosed_setOf_tendsto continuous_id

theorem tendsto_on_closed_adjoin_of_generators (α : I → B →⋆ₐ[ℂ] B) (l : Filter I)
    (hα : ∀ i, Isometry (α i)) (s : Set B)
    (hs : ∀ a ∈ s, Tendsto (fun i => α i a) l (𝓝 a)) :
    ∀ a ∈ (StarAlgebra.adjoin ℂ s).topologicalClosure,
      Tendsto (fun i => α i a) l (𝓝 a) := by
  have hle : StarAlgebra.adjoin ℂ s ≤ asymptoticFixedSubalgebra α l :=
    StarAlgebra.adjoin_le hs
  exact StarSubalgebra.topologicalClosure_minimal hle
    (asymptoticFixedSubalgebra_isClosed α l hα)

end CStarAbsorption
