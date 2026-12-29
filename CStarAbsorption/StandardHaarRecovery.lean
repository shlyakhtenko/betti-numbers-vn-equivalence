import CStarAbsorption.StandardHaarCircleCalculus
import CStarAbsorption.TraceStrongConvergence
import CStarAbsorption.HaarBicommutantRecovery
import CStarAbsorption.CyclicGNSInclusion

/-! Strong cutoff recovery of actual semicircular variables from their Haar unitaries. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem standardSemicircleRealCalculus_state_model (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (f : C(ℝ, ℂ)) :
    ψ.positiveMap (standardSemicircleRealCalculus ψ x hx f) =
      vacuumFunctional (semicircularGlobalCalculus Unit f) :=
  (standardSemicircleCalculus_state ψ x hx (f.restrict (Set.Icc (-2 : ℝ) 2))).trans
    (semicircularComplexCalculus_vacuum Unit _).symm

theorem standardSemicircleRealCalculus_vacuum_norm_sq (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (f : C(ℝ, ℂ)) :
    ‖traceHilbertRepresentation ψ (standardSemicircleRealCalculus ψ x hx f)
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)‖ ^ 2 =
      ‖semicircularGlobalCalculus Unit f (vacuum Unit)‖ ^ 2 := by
  simp only [traceHilbertRepresentation_inclusion, mul_one, norm_sq_eq_re_inner (𝕜 := ℂ),
    traceHilbertInclusion_inner]
  simpa only [map_mul, map_star] using congrArg Complex.re
    ((standardSemicircleRealCalculus_state_model ψ x hx (star f * f)).trans
      ((congrArg vacuumFunctional (semicircularGlobalCalculus_star_mul Unit f).symm).trans
        (vacuumFunctional_star_mul (semicircularGlobalCalculus Unit f)
          (semicircularGlobalCalculus Unit f))))

theorem standardSemicircleRealCalculus_coordinate (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    standardSemicircleRealCalculus ψ x hx semicircleGlobalCoordinate = x :=
  standardSemicircleCalculus_coordinate ψ x hx

theorem standardSemicircleCutoff_vacuum_norm_sq (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) :
    ‖traceHilbertRepresentation ψ (standardSemicircleCutoff ψ x hx n - x)
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)‖ ^ 2 =
      ‖(semicircularCutoffOperator Unit n - semicircularOperator Unit) (vacuum Unit)‖ ^ 2 := by
  simpa only [map_sub, standardSemicircleRealCalculus_coordinate,
    ← standardSemicircleCutoff_real_calculus, semicircularGlobalCalculus_sub,
    semicircularGlobalCalculus_coordinate] using
    standardSemicircleRealCalculus_vacuum_norm_sq ψ x hx
      (semicircleCutoffFunction n - semicircleGlobalCoordinate)

theorem standardSemicircleCutoff_vacuum_error_tendsto (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    Tendsto (fun n => traceHilbertRepresentation ψ (standardSemicircleCutoff ψ x hx n - x)
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((congrArg (fun f : ℕ → ℝ => Tendsto f atTop (𝓝 0))
      (funext (fun n => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (standardSemicircleCutoff_vacuum_norm_sq ψ x hx n)))).mpr
      (semicircularCutoffOperator_vacuum_norm_error_tendsto Unit))

theorem standardSemicircleCutoff_error_norm_le (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) :
    ‖standardSemicircleCutoff ψ x hx n - x‖ ≤ 4 := by
  linarith [norm_sub_le (standardSemicircleCutoff ψ x hx n) x,
    standardSemicircleCutoff_norm_le ψ x hx n, standardSemicircle_norm_le ψ x hx]

theorem standardSemicircleCutoff_strong_error_tendsto (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x)
    (ξ : TraceHilbert (faithfulTraceOfState ψ)) :
    Tendsto (fun n => traceHilbertRepresentation ψ (standardSemicircleCutoff ψ x hx n - x) ξ)
      atTop (𝓝 0) :=
  trace_bounded_vacuum_zero_strong ψ (fun n => standardSemicircleCutoff ψ x hx n - x)
    4 (by norm_num) (standardSemicircleCutoff_error_norm_le ψ x hx) atTop
    (standardSemicircleCutoff_vacuum_error_tendsto ψ x hx) ξ

theorem standardSemicircleCutoff_strong_tendsto (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x)
    (ξ : TraceHilbert (faithfulTraceOfState ψ)) :
    Tendsto (fun n => traceHilbertRepresentation ψ (standardSemicircleCutoff ψ x hx n) ξ)
      atTop (𝓝 (traceHilbertRepresentation ψ x ξ)) := by
  simpa only [map_sub, ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using
    (standardSemicircleCutoff_strong_error_tendsto ψ x hx ξ).add_const
      (traceHilbertRepresentation ψ x ξ)

theorem standardSemicircle_mem_haar_bicommutant (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    traceHilbertRepresentation ψ x ∈ operatorBicommutant
      ((StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1)).map
        (traceHilbertRepresentation ψ)) :=
  strong_limit_mem_operatorBicommutant _
    (fun n => traceHilbertRepresentation ψ (standardSemicircleCutoff ψ x hx n)) _
    (fun n => ⟨standardSemicircleCutoff ψ x hx n,
      standardSemicircleCutoff_mem_haar_elemental ψ x hx n, rfl⟩)
    (standardSemicircleCutoff_strong_tendsto ψ x hx)

theorem trace_elemental_map_le_bicommutant (ψ : FaithfulTracialState C) (x : C)
    (B : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState ψ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState ψ)))
    (h : traceHilbertRepresentation ψ x ∈ operatorBicommutant B) :
    (StarAlgebra.elemental ℂ x).map (traceHilbertRepresentation ψ) ≤
      (operatorBicommutant B).toStarSubalgebra :=
  StarSubalgebra.map_le_iff_le_comap.mpr
    (StarAlgebra.elemental.le_of_mem
      ((operatorBicommutant_isClosed B).preimage (map_continuous (traceHilbertRepresentation ψ))) h)

theorem standardSemicircleHaar_bicommutant_eq (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    operatorBicommutant ((StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1)).map
      (traceHilbertRepresentation ψ)) =
    operatorBicommutant ((StarAlgebra.elemental ℂ x).map (traceHilbertRepresentation ψ)) :=
  le_antisymm
    (operatorBicommutant_le_of_le _ _
      (trace_elemental_map_le_bicommutant ψ _ _
        (represented_mem_subalgebra_bicommutant (traceHilbertRepresentation ψ) _
          (standardSemicircleHaar_mem_elemental ψ x hx 1))))
    (operatorBicommutant_le_of_le _ _
      (trace_elemental_map_le_bicommutant ψ x _
        (standardSemicircle_mem_haar_bicommutant ψ x hx)))

end CStarAbsorption
