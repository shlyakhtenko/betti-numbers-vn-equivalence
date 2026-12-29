import Microstates.StoppedNoise
import Microstates.PrefixError

namespace Microstates.PrefixNoise
open PrefixError TraceSequence
open CocycleWeights PrefixTurn
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 3500000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))



variable {t : ℝ} (ht : 0 < t)

def index (d k n : ℕ) := if d ≤ n then 2^(n-d)*k else 0

theorem scale (d k n : ℕ) : index d k (d+n) = 2^n*k := by
  simp [index]

theorem le (d k n : ℕ) (hk : k ≤ 2^d) : index d k n ≤ 2^n := by
  by_cases h : d ≤ n
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [scale,pow_add,mul_comm]
    exact Nat.mul_le_mul_right _ hk
  simp [index,h]

theorem transfer {X : Type} [MetricSpace X] {a b : ℕ → X} {z : X} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ n, dist (a n) (b n)^2 ≤ r n)
    (hb : Tendsto b atTop (𝓝 z)) : Tendsto a atTop (𝓝 z) := by
  have hs := hr.sqrt
  rw [Real.sqrt_zero] at hs
  have hd : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun n => (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt (h n))) hs
  have hh := hd.add (tendsto_iff_dist_tendsto_zero.mp hb)
  rw [zero_add] at hh
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (b n) _) hh)

include ht
theorem tail_limit (d k : ℕ) (hk : k ≤ 2^d) (i : G × Fin m) :
    Tendsto (fun n => J (noise c ht i (d+n) (2^n*k))) atTop
      (𝓝 (J (motion c (mesh t d k) i))) := by
  have hd : Tendsto (fun n : ℕ => d+n) atTop atTop := by
    simpa only [Nat.add_comm _ d] using tendsto_add_atTop_nat d
  have hr := (((vanishes c t i).comp hd).pow 2).const_mul (2:ℝ)
  have q := hr.const_mul (mesh t d k)
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero,mul_zero] at q
  refine transfer (a := fun n => J (noise c ht i (d+n) (2^n*k)))
    (b := fun n => J (RotatedGrid.sum c (mesh t (d+n)) i (2^n*k)))
    q (fun n => ?_) (StoppedNoise.limit c ht d k i)
  have h := PrefixError.compare c ht i (d+n) (2^n*k) (by
    rw [← scale]; exact le d k (d+n) hk)
  rw [StoppedNoise.endpoint] at h
  exact h

theorem limit (d k : ℕ) (hk : k ≤ 2^d) (i : G × Fin m) :
    Converges (state (H G)) (fun n => noise c ht i n (index d k n))
      (motion c (mesh t d k) i) := by
  refine ⟨⟨2 * Real.sqrt t,by positivity,fun n => ?_⟩,?_⟩
  · exact (PrefixTurn.bound G (weight c i.1) ht n (index d k n) i).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (AdaptedLimit.mesh_le n _ (le d k n hk) ht.le)) (by norm_num))
  apply (tendsto_add_atTop_iff_nat d).mp
  simp only [Nat.add_comm _ d,scale]
  exact tail_limit c ht d k hk i

end
end Microstates.PrefixNoise
