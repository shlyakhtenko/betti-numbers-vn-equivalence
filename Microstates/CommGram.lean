import Microstates.DoubleComm

namespace Microstates.CommGram
open MatrixTuple MatrixSize RelativeUnitary GramAction ComplexTrace ContinuousLinearMap
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {n N : ℕ}

def Q (N : ℕ) (x : Space n N) : Space 1 N →L[ℝ] Space n N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ofMatrices (fun i => Complex.I • comm (matrix x i) (matrix y 0)) (by
        intro i
        change star (Complex.I • comm (matrix x i) (matrix y 0)) = _
        have he : star (matrix y 0) = matrix y 0 := (hermitian y 0).eq
        have hf : star (matrix x i) = matrix x i := (hermitian x i).eq
        rw [star_smul,show star Complex.I = -Complex.I by simp,RelativeUnitary.comm,
          star_sub,star_mul,star_mul,he,hf,neg_smul,← smul_neg,neg_sub]
        rfl)
      map_add' := by
        intro u v
        apply MatrixTuple.ext
        intro i
        simp only [matrix_add,matrix_ofMatrices,RelativeUnitary.comm,mul_add,add_mul,← smul_add]
        congr 1
        abel
      map_smul' := by
        intro a u
        apply MatrixTuple.ext
        intro i
        simp only [RingHom.id_apply,matrix_smul,matrix_ofMatrices,RelativeUnitary.comm,
          mul_smul_comm,smul_mul_assoc,← smul_sub,smul_comm Complex.I a] }

theorem cyclic (X A B : Mat N) :
    tr (comm X (comm X A) * B) = tr ((Complex.I • comm X A) * (Complex.I • comm X B)) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul]
  let C := comm X A
  change tr ((X*C - C*X)*B) = tr (-(C*(X*B-B*X)))
  rw [sub_mul,mul_sub,tr,tr,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_sub,
    mul_assoc X,Matrix.trace_mul_comm X,mul_assoc C X,mul_assoc C B]
  ring

theorem factor (x : Space n N) (u : Space 1 N) :
    DoubleComm.lap x u = adjoint (Q N x) (Q N x u) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,DoubleComm.lap,ContinuousLinearMap.sum_apply,sum_inner]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← pair_real]
  unfold pair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pair_real,pair,Fin.sum_univ_one]
  exact cyclic (matrix x i) (matrix u 0) (matrix v 0)

theorem bound (x : Space n N) {R : ℝ} (hr : 0 ≤ R) (hx : ∀ i, ‖matrix x i‖ ≤ R) :
    ‖Q N x‖ ≤ Real.sqrt n * (2*R) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← HilbertSchmidt.hs_incl,HilbertSchmidt.hs_sq,Finset.sum_div]
  calc
    _ ≤ ∑ _ : Fin n, (2*R*‖u‖)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← MatrixSize.square]
      change size (Complex.I • comm (matrix x i) (matrix u 0)) ^ 2 ≤ _
      rw [MatrixSize.smul,Complex.norm_I,one_mul]
      apply pow_le_pow_left₀ (nonneg _)
      refine (comm_norm _ _).trans ?_
      rw [MatrixSize.single]
      gcongr
      exact hx i
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc (Real.sqrt _),
        mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]

end
end Microstates.CommGram
