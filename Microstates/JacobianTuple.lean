import Microstates.JacobianSecant

namespace Microstates.JacobianTuple
open JacobianSecant ContinuousLinearMap
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (P : Fin m → Expr n) (X Y : Fin n → A)

def matrix (ht : ∀ a b, φ (a*b) = φ (b*a)) (P : Fin m → Expr n) (X Y : Fin n → A) :
    Vec φ n →L[ℂ] Vec φ m :=
  ∑ i, (adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin m => φ.GNS) i)).comp
    (JacobianSecant.diff φ ht X Y (P i))

theorem apply (v : Vec φ n) (i : Fin m) :
    matrix φ ht P X Y v i = JacobianSecant.diff φ ht X Y (P i) v := by
  rw [matrix,ContinuousLinearMap.sum_apply]
  simp only [comp_apply,Blocks.adjoint_proj_apply]
  exact congrArg (fun x : Vec φ m => x i)
    (Blocks.sum_single (WithLp.toLp 2 (fun j => JacobianSecant.diff φ ht X Y (P j) v)))

theorem difference :
    matrix φ ht P X Y (lift φ X - lift φ Y) =
      lift φ (fun i => eval X (P i) - eval Y (P i)) := by
  apply PiLp.ext
  intro i
  rw [apply,JacobianSecant.difference]
  rfl

theorem smooth {x y : ℂ → Fin n → A} (hx : ∀ i, ContDiff ℂ 1 (fun z => x z i))
    (hy : ∀ i, ContDiff ℂ 1 (fun z => y z i)) :
    ContDiff ℂ 1 (fun z => matrix φ ht P (x z) (y z)) := by
  unfold matrix
  exact ContDiff.sum fun i _ => contDiff_const.clm_comp (JacobianSecant.smooth φ ht hx hy (P i))

theorem lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    (h : ContDiff ℂ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖f 0 - f t‖ ≤ C*t := by
  obtain ⟨K,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : ℂ) 1) h.locallyLipschitz.locallyLipschitzOn
  refine ⟨K,K.coe_nonneg,fun t ht hu => ?_⟩
  have ha : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall,Real.norm_eq_abs,abs_of_nonneg ht] using hu
  simpa only [dist_eq_norm,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht] using hk.dist_le_mul 0 (Metric.mem_closedBall_self zero_le_one) t ha

theorem shift (S : Fin n → A) (z : ℂ) :
    lift φ (X + z • S) - lift φ X = z • lift φ S := by
  apply PiLp.ext
  intro i
  change TracialAction.embed φ (X i + z • S i) - TracialAction.embed φ (X i) = _
  rw [map_add,map_smul,add_sub_cancel_left]
  rfl

end
end Microstates.JacobianTuple
