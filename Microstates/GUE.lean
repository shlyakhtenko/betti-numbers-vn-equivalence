import Microstates.PackingReduction
import Mathlib.Probability.Independence.InfinitePi

/-! A common sequence of Gaussian matrices for all finite prefixes. -/
namespace Microstates.GUE
open MatrixTuple ProbabilityTheory MeasureTheory PackingReduction
open scoped GaussianPacking
noncomputable section

abbrev Labels (N : ℕ) := ℕ × Fin N × Fin N
abbrev Sample (N : ℕ) := Labels N → ℝ
def law (N : ℕ) : Measure (Sample N) :=
  Measure.infinitePi fun _ : Labels N => gaussianReal 0 1

instance (N : ℕ) : IsProbabilityMeasure (law N) := by unfold law; infer_instance

def blockCoords (m N : ℕ) (ω : Sample N) (i : Index m N) := ω (i.1.val,i.2)

theorem prefix_map (m N : ℕ) :
    (law N).map (blockCoords m N) = Measure.pi (fun _ : Index m N => gaussianReal 0 1) := by
  have hi : Function.Injective (fun i : Index m N => (i.1.val,i.2)) := by
    intro i j h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun p : Labels N => p.2) h)
  unfold law blockCoords
  rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

def sampleMatrix (N : ℕ) (ω : Sample N) (i : ℕ) : selfAdjoint (Mat N) :=
  ((N : ℝ)⁻¹ • (euclidean 1 N).symm
    (WithLp.toLp 2 (fun p : Index 1 N => ω (i,p.2))) : Space 1 N) 0

theorem first_eq (m N : ℕ) :
    first sampleMatrix m N = (fun x : Space m N => (N : ℝ)⁻¹ • x) ∘
      (euclidean m N).symm ∘ (WithLp.toLp 2) ∘ blockCoords m N := by
  funext ω
  apply MatrixTuple.ext
  intro j
  rfl

theorem law_first (m N : ℕ) :
    HasLaw (first sampleMatrix m N) (SmallBall.scaledGaussian (Space m N) N) (law N) := by
  have hm : Measurable (blockCoords m N) := by unfold blockCoords; fun_prop
  rw [first_eq]
  constructor
  · apply Measurable.aemeasurable
    fun_prop
  · unfold SmallBall.scaledGaussian
    rw [← Measure.map_map, ← Measure.map_map, ← Measure.map_map, prefix_map,
      map_pi_eq_stdGaussian, stdGaussian_map]
    all_goals fun_prop

end
end Microstates.GUE
