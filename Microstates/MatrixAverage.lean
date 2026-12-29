import Microstates.Admissible
import Microstates.OperatorAverage
import Microstates.AverageEnergy

/-!
# Dyadic averages in the real part of the matrix algebra

The operator norm controls both strong convergence and convergence of the coefficient
vectors. The first gives membership in the matrix algebra, the second preserves reality.
-/

namespace Microstates.MatrixAverage

open Complementation MatrixTrace MatrixL2 Averaging OperatorAverage Admissible Kernel
open Filter Topology

variable {F G : Type*} [Fintype F] [Group G]
local notation "D" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (D →L[ℂ] D)

/-- The unnormalized real matrix trace as a continuous real-linear functional. -/
noncomputable def traceCLM : M →L[ℝ] ℝ :=
  { toFun := tr
    map_add' := tr_add
    map_smul' := tr_smul
    cont := tr_continuous }

theorem traceCLM_apply (A : M) : traceCLM A = tr A := rfl

theorem finite_sum (T : ℕ → M) (hT : ∀ n, InAlgebra (T n) ∧ RealEntries (T n))
    (s : Finset ℕ) :
    InAlgebra (∑ n ∈ s, weight n • T n) ∧ RealEntries (∑ n ∈ s, weight n • T n) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨InAlgebra.zero, fun _ _ _ => rfl⟩
  | @insert n s hn ih =>
    rw [Finset.sum_insert hn]
    constructor
    · rw [← algebraMap_smul ℂ (weight n) (T n)]
      exact ((hT n).1.smul _).add ih.1
    · apply (realEntries_iff _).mpr
      intro p
      rw [coeff_add, coeff_smul]
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        Complex.add_im, Complex.smul_im, (realEntries_iff _).mp (hT n).2 p,
        (realEntries_iff _).mp ih.2 p, smul_zero, add_zero]

theorem real_algebra_limit (U : ℕ → M) (A : M)
    (hU : ∀ n, InAlgebra (U n) ∧ RealEntries (U n)) (h : Tendsto U atTop (𝓝 A)) :
    InAlgebra A ∧ RealEntries A := by
  constructor
  · apply MatrixLimit.inAlgebra_limit U (fun n => (hU n).1)
    intro v
    exact (ContinuousLinearMap.apply ℂ D v).continuous.continuousAt.tendsto.comp h
  · apply (realEntries_iff _).mpr
    intro p
    have hc := Complex.continuous_im.comp
      ((eval_continuous p).comp (AverageEnergy.continuous_coeff (G := G) (F := F)))
    exact tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp h)
      tendsto_const_nhds (Eventually.of_forall fun n => (realEntries_iff _).mp (hU n).2 p)

variable (T : ℕ → PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ]
    PiLp 2 (fun _ : F => GroupHilbert G))
  {P : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G)}
  (hP : IsStarProjection P) (hT : ∀ n, T n ∈ matrices P)

include hP hT

theorem mem : average T ∈ matrices P := by
  have ho := fun n => (hT n).2.2
  have hs := (OperatorAverage.summable T hP ho).hasSum.tendsto_sum_nat
  have hr := real_algebra_limit _ (average T)
    (fun n => finite_sum T (fun k => ⟨(hT k).1, (hT k).2.1⟩) (Finset.range n)) hs
  exact ⟨hr.1, hr.2, OperatorAverage.bounds T hP ho⟩

theorem hasSum_trace : HasSum (fun n => weight n * tr (T n)) (tr (average T)) := by
  have hs := (OperatorAverage.summable T hP (fun n => (hT n).2.2)).hasSum
  simpa only [Function.comp_def, map_smul, traceCLM_apply, smul_eq_mul, average] using
    hs.map traceCLM traceCLM.continuous

theorem trace : tr (average T) = ∑' n, weight n * tr (T n) :=
  (hasSum_trace T hP hT).tsum_eq.symm

/-- Index zero is the first matrix. The loss bound is uniform in the dyadic average. -/
theorem trace_loss {B : ℝ} (hB : 0 ≤ B)
    (hloss : ∀ n : ℕ, tr P - tr (T n) ≤ B / ((n : ℝ) + 1)) :
    tr P - tr (average T) ≤ B := by
  rw [trace T hP hT]
  exact Averaging.trace_loss (fun n => tr (T n)) (tr P) B hB
    (fun n => tr_nonneg (hT n).2.2.1) (fun n => tr_mono (hT n).2.2.2) hloss

end Microstates.MatrixAverage
