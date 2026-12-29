import Microstates.FusionStep

namespace Microstates.FusionLimit
open ProductFusion TraceSequence DyadicLimit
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
variable (G : Type) [Group G] {m : ℕ}

variable (w : Space (G × Fin m)) {t : ℝ} (ht : 0 < t)

local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

theorem bounded {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (a : ℕ → A) (x : A) (hu : ∀ n, a n ∈ unitary A)
    (h : Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (a n))
      atTop (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) x))) :
    Converges τ a x := by
  refine ⟨⟨1,zero_le_one,fun n => ?_⟩,h⟩
  rcases subsingleton_or_nontrivial A with hs|hs
  · rw [hs.elim (a n) 0,norm_zero]
    exact zero_le_one
  exact (CStarRing.norm_coe_unitary (⟨a n,hu n⟩ : unitary A)).le

variable (z : Space (G × Fin m))
include ht

theorem combined : Converges (state (H G)) (FusionStep.both G w z t) (V G z t).val :=
  bounded _ _ _ (FusionStep.unitary G w ht z)
    (PrefixLimit.transfer (state (H G)) _ (fun n => (approx G z ht n).val) _ _
      (FusionStep.unitary G w ht z) (fun n => (approx G z ht n).property)
      (FusionStep.estimate G w ht z) (DyadicLimit.limit G z ht))

theorem rotated :
    Converges (state (H G))
      (fun n => left (turned (inc (path G w) t n) (inc (path G (z-w)) t n)) (2^n))
      (star (V G w t).val * (V G z t).val) := by
  have hw := bounded (state (H G)) (fun n => (approx G w ht n).val) _
    (fun n => (approx G w ht n).property) (DyadicLimit.limit G w ht)
  have e (n : ℕ) := recover (inc (path G w) t n) (inc (path G (z-w)) t n)
    (ProductGrid.skew G (mesh t n) w (strict ht n) (by simp)) (2^n)
  simp only [e]
  exact hw.adj.mul (combined G w ht z)

end
end Microstates.FusionLimit
