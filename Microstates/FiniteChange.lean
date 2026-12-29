import Microstates.WeightedRotation

namespace Microstates.FiniteChange
open CStarAbsorption Filter InverseRotation DyadicMesh
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A}
    {S R U : ℝ → I → A} {V : ℝ → A} {t : ℝ}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def original (F : Finset I) (S : ℝ → I → A) (w : ℝ → I → ℂ) (V : ℝ → A) (t : ℝ) (n : ℕ) :=
  StepIsometry.integral F S w (fun _ _ => 1) (fun s _ => V s) (mesh t n) (2^n)

def rotated (F : Finset I) (R : ℝ → I → A) (w : ℝ → I → ℂ) (U : ℝ → I → A)
    (V : ℝ → A) (t : ℝ) (n : ℕ) :=
  StepIsometry.integral F R w U (fun s i => star (U s i) * V s) (mesh t n) (2^n)

omit [PartialOrder A] [StarOrderedRing A] in
theorem diff (F : Finset I) (w : ℝ → I → ℂ) (n : ℕ) :
    original F S w V t n - rotated F R w U V t n =
    ∑ i ∈ F, ∑ k ∈ Finset.range (2^n), w (mesh t n k) i •
      (error (fun s => U s i) (fun s => R s i) (fun s => S s i) (mesh t n) k *
        V (mesh t n k)) := by
  unfold original rotated StepIsometry.integral StepIsometry.slice
  rw [← Finset.sum_sub_distrib,Finset.sum_comm (s := F)]
  simp only [← Finset.sum_sub_distrib,StepIsometry.piece,error,increment,one_mul,sub_mul,
    mul_assoc,smul_sub]

theorem limit (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (rot : IncrementLaw.Law τ.positiveMap.toLinearMap W R)
    (hu : ∀ s ≥ 0, ∀ i, U s i ∈ W s) (un : ∀ s ≥ 0, ∀ i, U s i ∈ unitary A)
    (hv : Adapted W V) (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (ht : 0 < t) (hs : ∀ i, S 0 i = 0) (hr : ∀ i, R 0 i = 0)
    (hlim : ∀ i, Tendsto (fun n => J (RotationCauchy.approx
      (fun s => U s i) (fun s => S s i) t n)) atTop (𝓝 (J (R t i))))
    (F : Finset I) (w : ℝ → I → ℂ) (r : I → ℝ)
    (hw : ∀ i, ∀ s ∈ Set.Icc 0 t, ‖w s i‖ ≤ r i) :
    Tendsto (fun n => J (original F S w V t n - rotated F R w U V t n)) atTop (𝓝 0) := by
  classical
  have f := RotationCauchy.faithful τ
  have h (i : I) := WeightedRotation.limit τ law.mono
    (X := fun s => R s i) (Y := fun s => S s i) (U := fun s => U s i)
    (fun s h => rot.adapted s h i) (fun s h => law.adapted s h i)
    ((IncrementLaw.increments f rot).centered i) ((IncrementLaw.increments f law).centered i)
    (fun s h => hu s h i) hv vn ht (hs i)
    (ReverseIntegral.inverse τ law rot (fun s h => hu s h i) (fun s h => un s h i) i
      (hs i) (hr i) ht (hlim i)) (fun s => w s i) (r i) (hw i)
  simp_rw [diff, map_sum]
  simpa only [map_sum,Finset.sum_const_zero] using
    (tendsto_finsetSum F (fun i _ => h i))

end
end Microstates.FiniteChange
