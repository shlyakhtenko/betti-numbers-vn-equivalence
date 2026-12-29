import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Function.L2Space

/-! Integration of a field of projections over a possibly infinite measure space.
A uniform square integral bound gives the operator by taking U*U, with
(Ux)(ω) = Q(ω)x. No integrability in the operator norm is needed. -/
namespace Microstates.ProjectionIntegral

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q : Ω → H →L[ℂ] H}

/-- Hypotheses on the orbits of a projection field. -/
structure Bound (μ : Measure Ω) (Q : Ω → H →L[ℂ] H) : Prop where
  proj : ∀ ω, IsStarProjection (Q ω)
  mem : ∀ x, MemLp (fun ω => Q ω x) 2 μ
  le : ∀ x, (∫ ω, ‖Q ω x‖ ^ 2 ∂μ) ≤ ‖x‖ ^ 2

variable (b : Bound μ Q)

def Bound.lift : H →ₗ[ℂ] Lp H 2 μ where
  toFun x := (b.mem x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(b.mem (x+y)).coeFn_toLp, Lp.coeFn_add ((b.mem x).toLp _) ((b.mem y).toLp _),
      (b.mem x).coeFn_toLp, (b.mem y).coeFn_toLp] with ω h h' h₁ h₂
    rw [h, h', Pi.add_apply, h₁, h₂, map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(b.mem (c • x)).coeFn_toLp, Lp.coeFn_smul c ((b.mem x).toLp _),
      (b.mem x).coeFn_toLp] with ω h h' h₁
    simp only [RingHom.id_apply] at *
    rw [h, h', Pi.smul_apply, h₁, map_smul]

theorem Bound.lift_ae (x : H) : ⇑(b.lift x) =ᵐ[μ] fun ω => Q ω x :=
  (b.mem x).coeFn_toLp

theorem proj_inner {P : H →L[ℂ] H} (p : IsStarProjection P) (x y : H) :
    ⟪P x, P y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  rw [← adjoint_inner_right, ← star_eq_adjoint, p.isSelfAdjoint.star_eq,
    ← mul_apply, p.isIdempotentElem.eq]

theorem Bound.inner_ae (x y : H) :
    (fun ω => ⟪b.lift x ω, b.lift y ω⟫_ℂ) =ᵐ[μ] fun ω => ⟪x, Q ω y⟫_ℂ := by
  filter_upwards [b.lift_ae x, b.lift_ae y] with ω hx hy
  rw [hx, hy, proj_inner (b.proj ω)]

include b in
theorem Bound.integrable (x y : H) : Integrable (fun ω => ⟪x, Q ω y⟫_ℂ) μ :=
  (L2.integrable_inner (𝕜 := ℂ) (b.lift x) (b.lift y)).congr (b.inner_ae x y)

theorem Bound.norm_sq (x : H) : ‖b.lift x‖ ^ 2 = ∫ ω, ‖Q ω x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (b.lift x) (b.lift x))]
  apply integral_congr_ae
  filter_upwards [b.lift_ae x] with ω hx
  rw [hx, ← norm_sq_eq_re_inner]

def Bound.U : H →L[ℂ] Lp H 2 μ :=
  b.lift.mkContinuous 1 fun x => by
    rw [one_mul]
    exact le_of_sq_le_sq (by rw [b.norm_sq]; exact b.le x) (norm_nonneg _)

def Bound.X : H →L[ℂ] H := (adjoint b.U).comp b.U

theorem Bound.inner_X (x y : H) : ⟪x, b.X y⟫_ℂ = ∫ ω, ⟪x, Q ω y⟫_ℂ ∂μ := by
  rw [Bound.X, comp_apply, adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae (b.inner_ae x y)

theorem Bound.nonneg : 0 ≤ b.X :=
  (nonneg_iff_isPositive _).mpr (isPositive_adjoint_comp_self b.U)

theorem Bound.le_projection {P : H →L[ℂ] H} (p : IsStarProjection P)
    (h : ∀ ω, Q ω * P = Q ω) : b.X ≤ P := by
  have he (x : H) : b.lift (P x) = b.lift x := by
    apply Lp.ext
    filter_upwards [b.lift_ae (P x), b.lift_ae x] with ω h₁ h₂
    rw [h₁, h₂, ← mul_apply, h]
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro x
  have hP : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    rw [proj_inner p, ← adjoint_inner_left, ← star_eq_adjoint, p.isSelfAdjoint.star_eq]
  have hl : ‖b.U x‖ ^ 2 ≤ ‖P x‖ ^ 2 := by
    change ‖b.lift x‖ ^ 2 ≤ _
    rw [← he x, b.norm_sq]
    exact b.le (P x)
  rw [sub_apply, inner_sub_left, hP, Bound.X, comp_apply, adjoint_inner_left]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
  rw [RCLike.ofReal_re]
  exact ⟨rfl, sub_nonneg.mpr hl⟩

include b in
/-- Compression by any measurable subprojection preserves the square bound. -/
theorem Bound.of_dominated {D : Ω → H →L[ℂ] H}
    (hd : ∀ ω, IsStarProjection (D ω)) (h : ∀ ω, D ω * Q ω = D ω)
    (hm : ∀ x, AEStronglyMeasurable (fun ω => D ω x) μ) : Bound μ D := by
  have le (x : H) (ω : Ω) : ‖D ω x‖ ≤ ‖Q ω x‖ := calc
    _ = ‖D ω (Q ω x)‖ := by rw [← mul_apply, h]
    _ ≤ ‖D ω‖ * ‖Q ω x‖ := (D ω).le_opNorm _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hd ω).norm_le
  have mem (x : H) : MemLp (fun ω => D ω x) 2 μ :=
    (b.mem x).mono (hm x) (Filter.Eventually.of_forall (le x))
  refine ⟨hd, mem, fun x => le_trans ?_ (b.le x)⟩
  exact integral_mono (mem x).norm.integrable_sq (b.mem x).norm.integrable_sq
    fun ω => pow_le_pow_left₀ (norm_nonneg _) (le x ω) 2

end
end Microstates.ProjectionIntegral
