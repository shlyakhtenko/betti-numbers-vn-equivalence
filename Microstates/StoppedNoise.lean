import Microstates.RotationMoments

namespace Microstates.StoppedNoise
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


variable {t : ℝ} (ht : 0 < t) (d k : ℕ)

theorem nested (n j : ℕ) :
    mesh t (d+n) (j*k) = mesh (mesh t d k) n j := by
  simp only [mesh,Nat.cast_mul,pow_add]
  field_simp

theorem endpoint (n : ℕ) : mesh t (d+n) (2^n*k) = mesh t d k := by
  rw [nested]
  simp only [mesh,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

include ht in
theorem limit (i : G × Fin m) :
    Tendsto (fun n => J (RotatedGrid.sum c (mesh t (d+n)) i (2^n*k)))
      atTop (𝓝 (J (motion c (mesh t d k) i))) := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.mul_zero,DyadicMesh.zero,RotatedLimit.zero,RotatedGrid.sum,Finset.range_zero,
      Finset.sum_empty]
    exact tendsto_const_nhds
  have hp : 0 < mesh t d k := by unfold mesh; positivity
  let a : ℕ → Grid := fun n => ⟨mesh t (d+n),DyadicMesh.zero _ _,strict ht _⟩
  have h0 : Tendsto (fun n => J (RotationCauchy.approx (fun s => U c s i.1)
      (fun s => coord G s i) (mesh t d k) n)) atTop (𝓝 (J (motion c (mesh t d k) i))) := by
    simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
      InverseRotation.increment,star_star,sums,RotatedGrid.sum] using RotatedLimit.limit c hp i
  have q := CommonLimit.limit (state (H G)) (BrownianLaw.law G m)
    (V := fun s => U c s i.1) (fun s _ => CocyclePath.adapted c s i.1)
    (fun s => CocyclePath.unit c s i.1) hp i (CocyclePath.continuous c i.1)
    a (fun n => 2^n*k) (fun n j _ => ⟨j*k,nested d k n j⟩) (endpoint d k) h0
  simpa only [a,RotationDistance.run,InverseRotation.step,InverseRotation.increment,
    star_star,RotatedGrid.sum] using q

end
end Microstates.StoppedNoise
