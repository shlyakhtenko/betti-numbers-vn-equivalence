import Microstates.PrefixTurn
import Microstates.RotationMoments

namespace Microstates.PrefixError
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
set_option maxHeartbeats 3000000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))



variable {t : ℝ} (ht : 0 < t)
def radius (t : ℝ) (i : G × Fin m) (n : ℕ) :=
  Real.sqrt (2*(coeff G (weight c i.1) t * (1/2:ℝ)^n)) / (1 - Real.sqrt (1/2))

theorem vanishes (t : ℝ) (i : G × Fin m) :
    Tendsto (radius c t i) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (coeff G (weight c i.1) t)).const_mul 2
  simpa only [mul_zero,Real.sqrt_zero,zero_div] using h.sqrt.div_const (1 - Real.sqrt (1/2))

def noise (ht : 0 < t) (i : G × Fin m) (n k : ℕ) :=
  RotationBound.step (coord G) (mesh t n) (PrefixTurn.turn G (weight c i.1) ht n) i k

theorem distance {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
    (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (i : I) (a b : ℝ → A) (ha : InverseRotation.Adapted W a)
    (hb : InverseRotation.Adapted W b) (ua : ∀ s, a s ∈ unitary A)
    (ub : ∀ s, b s ∈ unitary A) (T : ℕ → ℝ) (k : ℕ)
    (p : InverseRotation.Partition T k (T k)) (r : ℝ)
    (h : ∀ j < k, dist (traceHilbertInclusion (faithfulTraceOfState τ) (a (T j)))
      (traceHilbertInclusion (faithfulTraceOfState τ) (b (T j))) ≤ r) :
    dist (traceHilbertInclusion (faithfulTraceOfState τ)
      (RotationDistance.run a (fun s => S s i) T k))
      (traceHilbertInclusion (faithfulTraceOfState τ)
      (RotationDistance.run b (fun s => S s i) T k)) ^ 2 ≤ T k * (2*r^2) := by
  classical
  have hf := RotationCauchy.faithful τ
  rw [dist_eq_norm,← map_sub,← RotationCauchy.sq]
  apply RotationDistance.compare i hf (IncrementLaw.increments hf law) ha hb ua ub p
  intro j hj
  rw [RotationCauchy.sq,map_sub,← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (h j hj) 2

include ht
theorem formula (i : G × Fin m) (n k : ℕ) :
    noise c ht i n k = RotationDistance.run (sample G (weight c i.1) t n)
      (fun s => coord G s i) (mesh t n) k := by
  simp only [RotationDistance.run,InverseRotation.step,InverseRotation.increment,star_star,
    PrefixTurn.node G _ ht]
  rfl

theorem pointwise (i : G × Fin m) (n k : ℕ) (hk : k ≤ 2^n) :
    dist (J (sample G (weight c i.1) t n (mesh t n k))) (J (U c (mesh t n k) i.1)) ≤
      radius c t i n := by
  rw [PrefixTurn.node G (weight c i.1) ht n k]
  exact PrefixBound.uniform G (weight c i.1) ht n k hk

theorem sampled_unit (i : G × Fin m) (n : ℕ) (s : ℝ) :
    sample G (weight c i.1) t n s ∈ unitary (Alg (H G)) :=
  DyadicPrefix.mem G (weight c i.1) ht n ⌊s / (t / 2^n)⌋₊

theorem run_bound (i : G × Fin m) (n k : ℕ) (hk : k ≤ 2^n) :
    dist (J (RotationDistance.run (sample G (weight c i.1) t n) (fun s => coord G s i) (mesh t n) k))
      (J (RotationDistance.run (fun s => U c s i.1) (fun s => coord G s i) (mesh t n) k)) ^ 2 ≤
      mesh t n k * (2 * radius c t i n ^ 2) :=
  distance (state (H G)) (BrownianLaw.law G m) i (sample G (weight c i.1) t n) (fun s => U c s i.1)
    (sampled G (weight c i.1) ht n) (fun s _ => CocyclePath.adapted c s i.1)
    (sampled_unit c ht i n) (fun s => CocyclePath.unit c s i.1) (mesh t n) k
    ⟨DyadicMesh.zero _ _,rfl,(strict ht n).monotone⟩ (radius c t i n)
    (fun j hj => pointwise c ht i n j (hj.le.trans hk))

theorem compare (i : G × Fin m) (n k : ℕ) (hk : k ≤ 2^n) :
    dist (J (noise c ht i n k)) (J (RotatedGrid.sum c (mesh t n) i k)) ^ 2 ≤
      mesh t n k * (2 * radius c t i n ^ 2) := by
  have h := run_bound c ht i n k hk
  rw [← formula c ht i n k] at h
  simpa only [RotationDistance.run,InverseRotation.step,InverseRotation.increment,
    star_star,RotatedGrid.sum] using h

end
end Microstates.PrefixError
