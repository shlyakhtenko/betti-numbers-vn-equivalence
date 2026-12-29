import Microstates.CutNorm
import Microstates.CutIntersection
import Microstates.MassTransport

/-!
# Covariance of the polar partial isometry of a cut operator

Unitary changes of coordinates intertwining two rectangular operators also
intertwine their positive factors and their polar partial isometries. Applying
this to right translations gives the covariance needed for mass transport.
-/

namespace Microstates.PolarCovariance

open Complementation ContinuousLinearMap PartialPolar RangeTrace Rectangular MatrixTrace MeasureTheory

section Hilbert

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {D E U V : H →L[ℂ] W} {T : H →L[ℂ] H} {S : W →L[ℂ] W}

theorem adjoint_intertwine (hT : T ∈ unitary _) (hS : S ∈ unitary _)
    (he : ∀ x, E (T x) = S (D x)) (y : W) : adjoint E (S y) = T (adjoint D y) := by
  have h : E.comp T = S.comp D := ContinuousLinearMap.ext he
  have ha := congrArg adjoint h
  rw [adjoint_comp, adjoint_comp, ← star_eq_adjoint T, ← star_eq_adjoint S] at ha
  have hb := DFunLike.congr_fun ha (S y)
  rw [comp_apply, comp_apply, ← mul_apply (star S) S, (Unitary.mem_iff.mp hS).1, one_apply] at hb
  rw [← hb, ← mul_apply T (star T), (Unitary.mem_iff.mp hT).2, one_apply]

/-- Uniqueness of the positive square root identifies the conjugated modulus. -/
theorem modulus_intertwine (hT : T ∈ unitary _) (hS : S ∈ unitary _)
    (he : ∀ x, E (T x) = S (D x)) (x : H) : modulus E (T x) = T (modulus D x) := by
  have ht (y : H) : star T (T y) = y := by
    rw [← mul_apply, (Unitary.mem_iff.mp hT).1, one_apply]
  have ht' (y : H) : T (star T y) = y := by
    rw [← mul_apply, (Unitary.mem_iff.mp hT).2, one_apply]
  have hm : modulus D * modulus D = (adjoint D).comp D :=
    CFC.sqrt_mul_sqrt_self _ ((nonneg_iff_isPositive _).mpr D.isPositive_adjoint_comp_self)
  have hc : modulus E = T * modulus D * star T := by
    refine CFC.sqrt_unique ?_ (star_right_conjugate_nonneg (CFC.sqrt_nonneg _) T)
    apply ContinuousLinearMap.ext
    intro y
    simp only [mul_apply, ht]
    rw [← mul_apply (modulus D) (modulus D), hm, comp_apply, ← adjoint_intertwine hT hS he,
      ← he, ht', comp_apply]
  rw [hc, mul_apply, ht, mul_apply]

/-- The identity on the range of the modulus extends by continuity to the
orthogonal complement of the kernel. Both sides vanish on the kernel. -/
theorem intertwine (hU : IsPolar D U) (hV : IsPolar E V)
    (hT : T ∈ unitary _) (hS : S ∈ unitary _)
    (he : ∀ x, E (T x) = S (D x)) (x : H) : V (T x) = S (U x) := by
  have hclosed : IsClosed {y | V (T y) = S (U y)} :=
    isClosed_eq (V.continuous.comp T.continuous) (S.continuous.comp U.continuous)
  have hsub : Set.range (modulus D) ⊆ {y | V (T y) = S (U y)} := by
    rintro _ ⟨y, rfl⟩
    change V (T (modulus D y)) = S (U (modulus D y))
    rw [← modulus_intertwine hT hS he, hV.factor, hU.factor, he]
  obtain ⟨y, hy, z, hz, rfl⟩ := D.ker.exists_add_mem_mem_orthogonal x
  rw [← closure_range_modulus D] at hz
  have hz' : V (T z) = S (U z) := closure_minimal hsub hclosed hz
  change D y = 0 at hy
  have hy' : E (T y) = 0 := by rw [he, hy, map_zero]
  rw [map_add, map_add, map_add U, map_add S, hV.vanishes _ hy', hU.vanishes _ hy,
    map_zero, hz']

end Hilbert

section Group

variable {G F I Ω : Type*} [Group G] [Fintype F] [Fintype I] [MeasurableSpace Ω]
local notation "HF" => PiLp 2 (fun _ : F ↦ GroupHilbert G)

omit [Group G] in
theorem diag_unitary (F : Type*) [Fintype F] {A : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hA : A ∈ unitary _) : diagMap F A ∈ unitary _ := by
  have hs : star (diagMap F A) = diagMap F (star A) := by
    rw [star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left]
    simpa only [star_star] using (Reducing.inner_diag (star A) x y).symm
  rw [Unitary.mem_iff, hs]
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    exact DFunLike.congr_fun (Unitary.mem_iff.mp hA).1 (x i)
  · apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    exact DFunLike.congr_fun (Unitary.mem_iff.mp hA).2 (x i)

variable (a : CutAction.Data G Ω)
    {D : PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : I ↦ GroupHilbert G)}
    {U : Ω → PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : I ↦ GroupHilbert G)}

omit [Fintype I] in
/-- The operator obtained by restricting D to the diagonal cut is covariant. -/
theorem cut_intertwine (hD : Equivariant D) (g : G) (ω : Ω) (x : HF) :
    (D.comp (CutNorm.diag a F (a.act g ω))) (diagMap F (rightRegularOperator g) x) =
      diagMap I (rightRegularOperator g) ((D.comp (CutNorm.diag a F ω)) x) := by
  change D (CutIntersection.cut F a (a.act g ω) (diagMap F (rightRegularOperator g) x)) = _
  rw [CutIntersection.cut_intertwine]
  exact hD _ (rightRegularOperator_mem_groupStarCentralizer g) _

theorem polar_intertwine (hD : Equivariant D)
    (hU : ∀ ω, IsPolar (D.comp (CutNorm.diag a F ω)) (U ω)) (g : G) (ω : Ω) (x : HF) :
    U (a.act g ω) (diagMap F (rightRegularOperator g) x) =
      diagMap I (rightRegularOperator g) (U ω x) :=
  intertwine (hU ω) (hU (a.act g ω)) (diag_unitary F (rightRegularOperator_unitary g))
    (diag_unitary I (rightRegularOperator_unitary g)) (cut_intertwine a hD g ω) x

/-- The coefficient hypothesis of the integrated trace identity. -/
theorem covariance (hD : Equivariant D)
    (hU : ∀ ω, IsPolar (D.comp (CutNorm.diag a F ω)) (U ω))
    (g : G) (ω : Ω) (j : I) (i : F) (k h : G) :
    entry (U (a.act g ω)) j i (groupDelta h) k = entry (U ω) j i (groupDelta (h * g)) (k * g) := by
  classical
  have hs : diagMap F (rightRegularOperator g)
      (PiLp.single 2 i (groupDelta (h * g))) = PiLp.single 2 i (groupDelta h) := by
    change Reducing.diag (rightRegularOperator g) _ = _
    rw [Reducing.diag_single]
    change (PiLp.single 2 i (rightRegular g (groupDelta (h * g))) : HF) = _
    rw [rightRegular_delta, mul_inv_cancel_right]
  rw [entry_apply, entry_apply, ← hs, polar_intertwine a hD hU]
  exact rightRegular_apply g k _

/-- Consequently the integrated traces of the initial and final projections agree. -/
theorem lintegral_trace_eq [Countable G] (hD : Equivariant D)
    (hU : ∀ ω, IsPolar (D.comp (CutNorm.diag a F ω)) (U ω))
    (hm : ∀ j i k h, Measurable (fun ω ↦ entry (U ω) j i (groupDelta h) k)) :
    (∫⁻ ω, ENNReal.ofReal (tr (D.comp (CutNorm.diag a F ω)).kerᗮ.starProjection) ∂a.μ) =
      ∫⁻ ω, ENNReal.ofReal (tr (D.comp (CutNorm.diag a F ω)).range.topologicalClosure.starProjection)
        ∂a.μ := by
  simpa only [fun ω ↦ (hU ω).initial, fun ω ↦ (hU ω).final] using
    MassTransport.lintegral_trace_eq a U hm (covariance a hD hU)

end Group
end Microstates.PolarCovariance
