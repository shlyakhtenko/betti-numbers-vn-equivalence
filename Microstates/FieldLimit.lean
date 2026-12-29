import Microstates.PowerLimit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Measurable fields of Hilbert space projections

Strong measurability is required separately on each orbit. For an arbitrary
positive field, first take the limit of the powers at each integer scale and
then let the scale tend to infinity. For any one operator the inner limit is
the kernel projection from some scale onward. This avoids a uniform norm bound,
measurability of the operator norm, and separability assumptions.
-/

namespace Microstates.FieldLimit

open ContinuousLinearMap Filter MeasureTheory Topology

variable {Ω H K L : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Strong measurability of all orbits of a field of operators. -/
def Orbits (A : Ω → H →L[ℂ] K) : Prop :=
  ∀ x, StronglyMeasurable (fun ω => A ω x)

theorem Orbits.eval {A : Ω → H →L[ℂ] K} (hA : Orbits A) {f : Ω → H}
    (hf : StronglyMeasurable f) : StronglyMeasurable (fun ω => A ω (f ω)) := by
  classical
  induction f, hf using StronglyMeasurable.induction' with
  | const x => exact hA x
  | @pcw f g s _ _ hs ihf ihg =>
    have he : (fun ω => A ω (s.piecewise f g ω)) =
        s.piecewise (fun ω => A ω (f ω)) (fun ω => A ω (g ω)) := by
      funext ω
      by_cases h : ω ∈ s <;> simp [Set.piecewise, h]
    rw [he]
    exact ihf.piecewise hs ihg
  | @lim u v _ _ ih ht =>
    refine stronglyMeasurable_of_tendsto atTop ih (tendsto_pi_nhds.mpr ?_)
    intro ω
    exact (A ω).continuous.continuousAt.tendsto.comp (ht ω)

theorem Orbits.comp {A : Ω → H →L[ℂ] K} {B : Ω → K →L[ℂ] L}
    (hB : Orbits B) (hA : Orbits A) : Orbits (fun ω => (B ω).comp (A ω)) :=
  fun x => hB.eval (hA x)

theorem Orbits.pow {T : Ω → H →L[ℂ] H} (hT : Orbits T) (n : ℕ) :
    Orbits (fun ω => T ω ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (show Orbits (fun _ : Ω => (1 : H →L[ℂ] H)) from
      fun _ => stronglyMeasurable_const)
  | succ n ih =>
    intro x
    simp only [pow_succ', mul_apply]
    exact hT.eval (ih x)

variable [CompleteSpace H] [CompleteSpace K]

/-- At a sufficiently large scale the powers recover the kernel projection. -/
theorem tendsto_kernel {T : H →L[ℂ] H} (hT : 0 ≤ T) {c : ℝ} (hc : ‖T‖ < c) (x : H) :
    Tendsto (fun n : ℕ => ((1 - c⁻¹ • T) ^ n) x) atTop (𝓝 (T.ker.starProjection x)) := by
  have hc' : 0 < c := (norm_nonneg _).trans_lt hc
  have hp : 0 ≤ c⁻¹ • T := smul_nonneg (inv_pos.mpr hc').le hT
  have hle : c⁻¹ • T ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ hp, norm_smul_of_nonneg (inv_pos.mpr hc').le,
      inv_mul_le_iff₀ hc', mul_one]
    exact hc.le
  refine PowerLimit.tendsto_of_fixed (sub_nonneg.mpr hle) (sub_le_self _ hp) T.ker ?_ x
  intro y
  change T y = 0 ↔ (1 - c⁻¹ • T) y = y
  rw [sub_apply, one_apply, smul_apply, sub_eq_self, smul_eq_zero,
    or_iff_right (inv_pos.mpr hc').ne']

theorem Orbits.kernel_of_nonneg {T : Ω → H →L[ℂ] H} (hT : Orbits T) (hp : ∀ ω, 0 ≤ T ω) :
    Orbits (fun ω => (T ω).ker.starProjection) := by
  intro x
  let U (m : ℕ) (ω : Ω) := 1 - (m : ℝ)⁻¹ • T ω
  have hu (m : ℕ) : Orbits (U m) :=
    fun y => stronglyMeasurable_const.sub ((hT y).const_smul' (m : ℝ)⁻¹)
  let f (m n : ℕ) (ω : Ω) := ((U m ω) ^ n) x
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun m ω => limUnder atTop (fun n => f m n ω)) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro m
    exact StronglyMeasurable.limUnder (f := f m) (fun n => ((hu m).pow n) x)
  intro ω
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖T ω‖)] with m hm
  exact (tendsto_kernel (hp ω) hm x).limUnder_eq

/-- The kernel is the kernel of the positive Gram operator. -/
theorem Orbits.kernel {A : Ω → H →L[ℂ] K} (hA : Orbits A)
    (ha : Orbits (fun ω => adjoint (A ω))) :
    Orbits (fun ω => (A ω).ker.starProjection) := by
  have hg := (ha.comp hA).kernel_of_nonneg fun ω =>
    (nonneg_iff_isPositive _).mpr (A ω).isPositive_adjoint_comp_self
  simpa only [ker_adjoint_comp_self] using hg

/-- Projection onto the orthogonal complement of the kernel. -/
theorem Orbits.initial {A : Ω → H →L[ℂ] K} (hA : Orbits A)
    (ha : Orbits (fun ω => adjoint (A ω))) :
    Orbits (fun ω => (A ω).kerᗮ.starProjection) := by
  intro x
  simp only [Submodule.starProjection_orthogonal', sub_apply, one_apply]
  exact stronglyMeasurable_const.sub (hA.kernel ha x)

/-- Projection onto the closure of the range, whether or not the range is closed. -/
theorem Orbits.closedRange {A : Ω → H →L[ℂ] K} (hA : Orbits A)
    (ha : Orbits (fun ω => adjoint (A ω))) :
    Orbits (fun ω => (A ω).range.topologicalClosure.starProjection) := by
  have hh : Orbits (fun ω => adjoint (adjoint (A ω))) := by simpa using hA
  simpa only [orthogonal_ker, adjoint_adjoint] using ha.initial hh

/-- An intersection can be specified by its common fixed vectors. -/
theorem Orbits.intersection {P Q : Ω → H →L[ℂ] H} (hP : Orbits P) (hQ : Orbits Q)
    (hp : ∀ ω, IsStarProjection (P ω)) (hq : ∀ ω, IsStarProjection (Q ω))
    (S : Ω → Submodule ℂ H) [∀ ω, (S ω).HasOrthogonalProjection]
    (hs : ∀ ω y, y ∈ S ω ↔ P ω y = y ∧ Q ω y = y) :
    Orbits (fun ω => (S ω).starProjection) := by
  have hc : Orbits (fun ω => P ω * Q ω * P ω) := (hP.comp hQ).comp hP
  intro x
  refine stronglyMeasurable_of_tendsto atTop (fun n => hc.pow n x) (tendsto_pi_nhds.mpr ?_)
  intro ω
  exact PowerLimit.tendsto_compression (hp ω) (hq ω) (S ω) (hs ω) x

theorem intersection_projection (U V : Ω → Submodule ℂ H)
    [∀ ω, (U ω).HasOrthogonalProjection] [∀ ω, (V ω).HasOrthogonalProjection]
    [∀ ω, (U ω ⊓ V ω).HasOrthogonalProjection]
    (hu : Orbits (fun ω => (U ω).starProjection))
    (hv : Orbits (fun ω => (V ω).starProjection)) :
    Orbits (fun ω => (U ω ⊓ V ω).starProjection) := by
  apply hu.intersection hv (fun _ => isStarProjection_starProjection)
    (fun _ => isStarProjection_starProjection) (fun ω => U ω ⊓ V ω)
  intro ω y
  simp only [Submodule.mem_inf, Submodule.starProjection_eq_self_iff]

end Microstates.FieldLimit
