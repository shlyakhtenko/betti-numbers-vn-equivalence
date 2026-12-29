import Microstates.SignedFrame

namespace Microstates.FrameAdjoint
open SignedGram PositiveMatrix Complementation DiagonalNoise ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (L : W G n →ₗᵢ[ℂ] H)

def get (i : Fin n) : H →L[ℂ] GroupHilbert G :=
  c • (PiLp.proj 2 (fun _ : Fin n => GroupHilbert G) i).comp (adjoint L.toContinuousLinearMap)

theorem coeff (i : Fin n) (a : G) (x : H) :
    get L i x a = c * ⟪L (basic (i,a)),x⟫_ℂ := by
  rw [← groupDelta_inner,get,smul_apply,inner_smul_right,comp_apply,
    ← adjoint_inner_left,Blocks.adjoint_proj_apply,adjoint_inner_right]
  rfl

theorem recover (x : H) (v : W G n) (h : L v = c • x) (i : Fin n) :
    get L i x = v i := by
  have e := (isometry_iff_adjoint_comp_self L.toContinuousLinearMap).mp L.isometry
  have he := congrArg (fun f : W G n →L[ℂ] W G n => f v) e
  change adjoint L.toContinuousLinearMap (L v) = v at he
  rw [h,map_smul] at he
  exact congrArg (fun z : W G n => z i) he

theorem energy (x : H) : ∑ i, ‖get L i x‖^2 ≤ ‖x‖^2 / 2 := by
  have hc : ‖c‖^2 = 1 / 2 := by
    simpa [norm_mul,sq] using congrArg norm scale
  let T := adjoint L.toContinuousLinearMap
  have ht : ‖T‖ ≤ 1 := by
    unfold T
    rw [LinearIsometryEquiv.norm_map]
    exact L.norm_toContinuousLinearMap_le
  have h : ‖T x‖ ≤ ‖x‖ := by
    simpa using T.le_of_opNorm_le ht x
  change ∑ i, ‖c • (T x i)‖^2 ≤ _
  simp only [norm_smul,mul_pow,hc,← Finset.mul_sum]
  rw [← PiLp.norm_sq_eq_of_L2]
  nlinarith [norm_nonneg (T x)]

end
end Microstates.FrameAdjoint
