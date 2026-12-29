import CStarAbsorption.PrefixResolvent
import FreeComplements.Group.AmplifyingWord

/-! # Rectangular fixed-resolvent energy and exact Fox-kernel preservation -/

namespace FreeComplements
open Complementation CStarAbsorption
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable def rectangularResolvent (R : E →L[ℂ] F) : F →L[ℂ] F :=
  Ring.inverse (1 + R.comp R.adjoint)

noncomputable def rectangularResolventVector (R : E →L[ℂ] F) (v : F) : E :=
  R.adjoint (rectangularResolvent R v)

theorem rectangularGram_nonneg (R : E →L[ℂ] F) : 0 ≤ R.comp R.adjoint :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mpr R.isPositive_self_comp_adjoint

theorem rectangularResolvent_inverse (R : E →L[ℂ] F) :
    (1 + R.comp R.adjoint) * rectangularResolvent R = 1 := by
  exact Ring.mul_inverse_cancel _ (isUnit_one_add_positive _ (rectangularGram_nonneg R))

theorem rectangularResolvent_equation (R : E →L[ℂ] F) (v : F) :
    rectangularResolvent R v + R (R.adjoint (rectangularResolvent R v)) = v := by
  exact DFunLike.congr_fun (rectangularResolvent_inverse R) v

theorem rectangularResolvent_residual (R : E →L[ℂ] F) (v : F) :
    R (rectangularResolventVector R v) - v = -rectangularResolvent R v := by
  have he := rectangularResolvent_equation R v
  change R (R.adjoint (rectangularResolvent R v)) - v = _
  nth_rw 2 [← he]
  abel

theorem rectangularResolvent_energy (R : E →L[ℂ] F) (v : F) :
    ‖rectangularResolventVector R v‖ ^ 2 +
      ‖R (rectangularResolventVector R v) - v‖ ^ 2 =
        (inner ℂ v (rectangularResolvent R v)).re := by
  rw [rectangularResolvent_residual, norm_neg]
  have he := congrArg (fun w => (inner ℂ w (rectangularResolvent R v)).re)
    (rectangularResolvent_equation R v)
  have hnorm (x : F) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hnormE (x : E) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  simp only [inner_add_left, Complex.add_re,
    ← R.adjoint_inner_right (R.adjoint (rectangularResolvent R v))
      (rectangularResolvent R v), hnorm, hnormE] at he
  simpa only [rectangularResolventVector, add_comm] using he

theorem rectangularResolventVector_fixed (R : E →L[ℂ] F) (P : E →L[ℂ] E)
    (hs : P.adjoint = P) (hR : R.comp P = R) (v : F) :
    P (rectangularResolventVector R v) = rectangularResolventVector R v := by
  have ha := congrArg (fun T : E →L[ℂ] F => T.adjoint) hR
  simp only [ContinuousLinearMap.adjoint_comp, hs] at ha
  exact congrArg (fun T : F →L[ℂ] E => T (rectangularResolvent R v)) ha

theorem foxAmplifyingRow_comp_projection {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    (foxAmplifyingRow hg j m).comp (foxKernelProjection hg) = foxAmplifyingRow hg j m := by
  unfold foxAmplifyingRow
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    (foxKernelProjection_properties hg).2.1]

noncomputable def foxRegularizedVector {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) :=
  rectangularResolventVector (foxAmplifyingRow hg j m) (groupDelta 1)

theorem foxRegularizedVector_fixed {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    foxKernelProjection hg (foxRegularizedVector hg j m) = foxRegularizedVector hg j m :=
  rectangularResolventVector_fixed _ _ (foxKernelProjection_properties hg).1
    (foxAmplifyingRow_comp_projection hg j m) _

theorem foxRegularizedVector_kernel {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    foxRow g (foxRegularizedVector hg j m) = 0 := by
  exact (Set.ext_iff.mp (foxKernelProjection_properties hg).2.2.2.1 _).mp
    ⟨foxRegularizedVector hg j m, foxRegularizedVector_fixed hg j m⟩

theorem foxRegularizedVector_energy {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    ‖foxRegularizedVector hg j m‖ ^ 2 +
      ‖foxAmplifyingRow hg j m (foxRegularizedVector hg j m) - groupDelta 1‖ ^ 2 =
        (groupVectorFunctional (rectangularResolvent (foxAmplifyingRow hg j m))).re :=
  rectangularResolvent_energy _ _

end FreeComplements
