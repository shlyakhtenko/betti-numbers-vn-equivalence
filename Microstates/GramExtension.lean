import Microstates.MatrixSize
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Microstates.GramExtension
open MatrixTuple
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section

theorem match_range {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (A B : U →ₗ[ℂ] V) (h : ∀ x, ‖A x‖ = ‖B x‖) :
    ∃ W : V →ₗᵢ[ℂ] V, ∀ x, W (A x) = B x := by
  classical
  have he {x y : U} (e : A x = A y) : B x = B y := by
    apply sub_eq_zero.mp
    rw [← map_sub,← norm_eq_zero,← h,map_sub,e,sub_self,norm_zero]
  choose f hf using fun v : LinearMap.range A => v.property
  let L : LinearMap.range A →ₗᵢ[ℂ] V := {
    toFun := fun v => B (f v)
    map_add' := by
      intro x y
      rw [← map_add]
      apply he
      rw [hf,map_add,hf,hf]
      rfl
    map_smul' := by
      intro c x
      rw [RingHom.id_apply,← map_smul]
      apply he
      rw [hf,map_smul,hf]
      rfl
    norm_map' := fun v => by change ‖B (f v)‖ = _; rw [← h,hf]; rfl }
  refine ⟨L.extend,fun x => ?_⟩
  let v : LinearMap.range A := ⟨A x,x,rfl⟩
  exact (L.extend_apply v).trans (he (hf v))

theorem rotate {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℂ)
    (h : Aᴴ * A = Bᴴ * B) : ∃ u : unitary (Mat M), u.val * A = B := by
  have e := congrArg (Matrix.toLpLin 2 2) h
  rw [Matrix.toLpLin_mul 2 2 2,Matrix.toLpLin_mul 2 2 2] at e
  have he (x) : ‖Matrix.toEuclideanLin A x‖ = ‖Matrix.toEuclideanLin B x‖ := by
    have hh := LinearMap.congr_fun e x
    change Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A x) =
      Matrix.toEuclideanLin Bᴴ (Matrix.toEuclideanLin B x) at hh
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hh
    have ho := congrArg (fun y => inner ℂ y x) hh
    simp only [LinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K] at ho
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast ho)
  obtain ⟨W,hw⟩ := match_range _ _ he
  obtain ⟨u,hu⟩ := Matrix.toEuclideanLin.surjective W.toLinearMap
  have hs : star u * u = 1 := by
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul 2 2 2,Matrix.toLpLin_one]
    change (Matrix.toEuclideanLin uᴴ).comp (Matrix.toEuclideanLin u) = _
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hu]
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left]
    exact W.inner_map_map x y
  refine ⟨⟨u,hs,mul_eq_one_comm.mp hs⟩,?_⟩
  apply (Matrix.toLpLin 2 2).injective
  rw [Matrix.toLpLin_mul 2 2 2]
  change (Matrix.toEuclideanLin u).comp (Matrix.toEuclideanLin A) = _
  rw [hu]
  exact LinearMap.ext hw

end
end Microstates.GramExtension
