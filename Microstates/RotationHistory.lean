import Microstates.FreshRotation
import Microstates.RotationMoments

namespace Microstates.RotationHistory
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



theorem convergence_grid (t : ℝ) (ht : 0 ≤ t) (g : ℕ → Grid) (b : ℕ → ℕ)
    (incl : TailGrid.Contains g t) (hb : ∀ n, (g n).time (b n) = t) (i : G × Fin m) :
    TraceSequence.Converges (state (H G))
      (fun n => RotationBound.step (coord G (m := m)) (g n).time (turns c ∘ (g n).time) i (b n))
      (motion c t i) := by
  change TraceSequence.Converges (state (H G))
    (fun n => RotatedGrid.sum c (g n).time i (b n)) (motion c t i)
  rcases ht.eq_or_lt with rfl|ht
  · have h (n : ℕ) : b n = 0 := (g n).strictTime.injective ((hb n).trans (g n).zero.symm)
    simp only [h,RotatedLimit.zero,RotatedGrid.sum,Finset.range_zero,Finset.sum_empty]
    exact TraceSequence.const _ _
  constructor
  · refine ⟨2 * Real.sqrt t,by positivity,fun n => ?_⟩
    simpa only [hb n,(g n).zero,sub_zero] using
      RotatedGrid.bound c _ (g n).strictTime (g n).zero.ge i (b n)
  · have h0 : Tendsto (fun n => J (RotationCauchy.approx (fun s => U c s i.1)
        (fun s => coord G s i) t n)) atTop (𝓝 (J (motion c t i))) := by
      simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
        InverseRotation.increment,star_star,sums,RotatedGrid.sum] using RotatedLimit.limit c ht i
    have q := CommonLimit.limit (state (H G)) (BrownianLaw.law G m)
      (V := fun s => U c s i.1) (fun s _ => CocyclePath.adapted c s i.1)
      (fun s => CocyclePath.unit c s i.1) ht i (CocyclePath.continuous c i.1)
      g b incl hb h0
    simpa only [RotationDistance.run,InverseRotation.step,InverseRotation.increment,
      star_star,RotatedGrid.sum] using q

theorem free {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) :
    Free (state (H G)).positiveMap.toLinearMap
      (TimeRestriction.sides (AdaptedLimit.past G m s) (fun i => motion c t i - motion c s i)) :=
  FreshRotation.free (u := turns c) hs ht (BrownianLaw.law G m)
    (fun r _ i => CocyclePath.adapted c r i.1) (HistoryFree.free G m hs ht) (convergence_grid c)

end
end Microstates.RotationHistory
