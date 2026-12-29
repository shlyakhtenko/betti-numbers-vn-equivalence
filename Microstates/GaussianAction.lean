import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The orthogonal action on the Gaussian path space

A finite linear combination of coordinates has the same law after an orthogonal
change of indices. Characteristic functions therefore give equality of the finite
dimensional laws, and uniqueness of the projective limit gives equality on the
whole product σ-algebra. The shifts act on paths by precomposition with the inverse.
-/

namespace Microstates.GaussianAction

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

variable {Ω H ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- Representatives need only agree outside a null set for each finite combination. -/
theorem combination_ae (a : ι → ℝ) (u : ι → H) (s : Finset ι) :
    (fun ω => ∑ i ∈ s, a i • W (u i) ω) =ᵐ[μ] W (∑ i ∈ s, a i • u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact (Lp.coeFn_zero ℝ 2 μ).symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, map_add, map_smul]
    simp only [Finset.sum_insert hi]
    exact ((Lp.coeFn_smul (a i) (W (u i))).symm.add ih).trans (Lp.coeFn_add _ _).symm

theorem measurable_sample (u : ι → H) : Measurable (fun ω i => W (u i) ω) :=
  measurable_pi_lambda _ fun i => (Lp.stronglyMeasurable (W (u i))).measurable

variable (law : ∀ x, μ.map (W x) = gaussianReal 0 (‖x‖₊ ^ 2))

include law in
theorem combination_law [Fintype ι] (a : ι → ℝ) (u : ι → H) :
    μ.map (fun ω => ∑ i, a i • W (u i) ω) =
      gaussianReal 0 (‖∑ i, a i • u i‖₊ ^ 2) :=
  (Measure.map_congr (combination_ae W a u Finset.univ)).trans (law _)

private theorem dual_coefficients [Fintype ι] (L : StrongDual ℝ (ι → ℝ)) :
    ∃ a : ι → ℝ, ∀ z : ι → ℝ, L z = ∑ i, a i • z i := by
  classical
  let f (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  refine ⟨fun i => f i 1, fun z => ?_⟩
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) L z]
  apply Finset.sum_congr rfl
  intro i _
  change f i (z i) = f i 1 • z i
  rw [smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable [IsProbabilityMeasure μ]

include law in
/-- All finite dimensional distributions are invariant, even for dependent coordinates. -/
theorem finite_law [Fintype ι] (T : H ≃ₗᵢ[ℝ] H) (u : ι → H) :
    μ.map (fun ω i => W (u i) ω) = μ.map (fun ω i => W (T (u i)) ω) := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, ha⟩ := dual_coefficients L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (measurable_sample W u),
    Measure.map_map L.continuous.measurable (measurable_sample W (fun i => T (u i)))]
  have he (v : ι → H) : L ∘ (fun ω i => W (v i) ω) = fun ω => ∑ i, a i • W (v i) ω :=
    funext fun _ => ha _
  rw [he u, he (fun i => T (u i)), combination_law W law, combination_law W law]
  simp only [← map_smul, ← map_sum, T.nnnorm_map]

/-- The canonical probability measure on all real functions on H. -/
def pathLaw : Measure (H → ℝ) := μ.map (fun ω x => W x ω)

instance pathLaw_probability : IsProbabilityMeasure (pathLaw W) :=
  Measure.isProbabilityMeasure_map (measurable_sample W (fun i : H => i)).aemeasurable

include law in
theorem law_eq (T : H ≃ₗᵢ[ℝ] H) :
    μ.map (fun ω x => W x ω) = μ.map (fun ω x => W (T x) ω) := by
  let P := fun s : Finset H => μ.map (fun ω (i : s) => W i.val ω)
  haveI : ∀ s : Finset H, IsFiniteMeasure (P s) := fun _ => by unfold P; infer_instance
  refine IsProjectiveLimit.unique (α := fun _ : H => ℝ) (P := P) ?_ ?_
  · intro s
    rw [Measure.map_map s.measurable_restrict (measurable_sample W (fun i : H => i))]
    rfl
  · intro s
    rw [Measure.map_map s.measurable_restrict (measurable_sample W T)]
    exact (finite_law W law T (fun i : s => i.val)).symm

/-- Precomposition with the inverse makes the shifts a left action. -/
def shift (T : H ≃ₗᵢ[ℝ] H) : (H → ℝ) ≃ᵐ (H → ℝ) where
  toFun f x := f (T.symm x)
  invFun f x := f (T x)
  left_inv f := funext fun x => congrArg f (T.symm_apply_apply x)
  right_inv f := funext fun x => congrArg f (T.apply_symm_apply x)
  measurable_toFun := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem shift_one (f : H → ℝ) : shift (1 : H ≃ₗᵢ[ℝ] H) f = f := rfl

theorem shift_mul (T S : H ≃ₗᵢ[ℝ] H) (f : H → ℝ) :
    shift (T * S) f = shift T (shift S f) := rfl

include law in
theorem measurePreserving_shift (T : H ≃ₗᵢ[ℝ] H) :
    MeasurePreserving (shift T) (pathLaw W) (pathLaw W) := by
  refine ⟨(shift T).measurable, ?_⟩
  rw [pathLaw, Measure.map_map (shift T).measurable (measurable_sample W (fun i : H => i))]
  exact (law_eq W law T.symm).symm

/-- Coordinate process on path space. -/
def coord (x : H) (f : H → ℝ) : ℝ := f x

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem measurable_coord (x : H) : Measurable (coord x) := measurable_pi_apply _

theorem coord_shift (T : H ≃ₗᵢ[ℝ] H) (x : H) (f : H → ℝ) :
    coord x (shift T f) = coord (T.symm x) f := rfl

include law in
omit [IsProbabilityMeasure μ] in
theorem coord_law (x : H) :
    (pathLaw W).map (coord x) = gaussianReal 0 (‖x‖₊ ^ 2) := by
  rw [pathLaw, Measure.map_map (measurable_coord x) (measurable_sample W (fun i : H => i))]
  exact law x

omit [IsProbabilityMeasure μ] in
theorem coord_add_ae (x y : H) :
    ∀ᵐ f ∂pathLaw W, coord (x + y) f = coord x f + coord y f := by
  rw [pathLaw, ae_map_iff (measurable_sample W (fun i : H => i)).aemeasurable
    (measurableSet_eq_fun (measurable_coord (x + y)) ((measurable_coord x).add (measurable_coord y)))]
  change ∀ᵐ ω ∂μ, W (x + y) ω = W x ω + W y ω
  rw [map_add]
  exact Lp.coeFn_add _ _

end

end Microstates.GaussianAction
