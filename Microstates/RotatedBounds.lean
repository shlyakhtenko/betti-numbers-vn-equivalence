import Microstates.RotatedLaw
import CStarAbsorption.FaithfulMomentNorm

namespace Microstates.RotatedBounds
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))



theorem isometry {x y : Alg (H G)} (p : Match c x y) : ‖y‖ = ‖x‖ := by
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun he => by
    have h := (state (H G)).normalized
    rw [he,map_zero] at h
    exact zero_ne_one h⟩
  apply faithfulState_norm_eq_of_square_moments (state (H G))
  intro n
  apply RotationMoments.trace c
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact JointRotation.base (one_mem _)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul (p.adj.mul p)

theorem holder (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (i : G × Fin m) :
    ‖motion c b i - motion c a i‖ ≤ 2 * Real.sqrt (b-a) := by
  rw [isometry c (RotationGraph.sub (coordinate c (ha.trans hab) i) (coordinate c ha i)),
    coord, coord, ← map_sub]
  exact (StarAlgEquiv.norm_map (BrownianOrbit.act G i.1) _).le.trans
    (BrownianNoise.holder G i.2 ha hab)

theorem adjoint (t : ℝ) (ht : 0 ≤ t) (i : G × Fin m) :
    star (motion c t i) = motion c t i := by
  apply (RotationGraph.equality (BrownianLaw.law G m)
    (fun s _ i => CocyclePath.adapted c s i.1) (coordinate c ht i).adj (coordinate c ht i)).mpr
  rw [coord, ← map_star]
  exact congrArg _ (FieldSeries.symmetric _ _ _ _ _ _).star_eq

end
end Microstates.RotatedBounds
