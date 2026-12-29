import Microstates.CornerComparison

namespace Microstates.CentralSeparation
open VonNeumannAlgebra ContinuousLinearMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

def kernel (N : VonNeumannAlgebra H) (q : N.toStarSubalgebra) : Submodule ℂ H where
  carrier := {x | ∀ a : N.toStarSubalgebra, q.val (a.val x) = 0}
  zero_mem' a := by simp
  add_mem' h k a := by rw [map_add,map_add,h a,k a,add_zero]
  smul_mem' c _ h a := by rw [map_smul,map_smul,h a,smul_zero]

theorem closed (N : VonNeumannAlgebra H) (q : N.toStarSubalgebra) :
    IsClosed (kernel N q : Set H) := by
  change IsClosed {x | ∀ a : N.toStarSubalgebra, q.val (a.val x) = 0}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const

theorem reducing (K : Submodule ℂ H) [K.HasOrthogonalProjection] (D : VonNeumannAlgebra H)
    (h : ∀ b ∈ D, ∀ x ∈ K, b x ∈ K) : K.starProjection ∈ D.commutant := by
  apply mem_commutant_iff.mpr
  intro b hb
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply,mul_apply]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h b hb _ (K.starProjection_apply_mem x))
  intro y hy
  rw [← map_sub,← adjoint_inner_right,← star_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero x _ (h _ (star_mem hb) _ hy)

theorem separate (N : VonNeumannAlgebra H) (p q : N.toStarSubalgebra)
    (h : ∀ a : N.toStarSubalgebra, q*a*p = 0) :
    ∃ z : N.toStarSubalgebra, z ∈ Subalgebra.center ℂ N.toStarSubalgebra ∧
      star z = z ∧ z*z = z ∧ z*p = p ∧ q*z = 0 := by
  let K := kernel N q
  letI : CompleteSpace K := (closed N q).completeSpace_coe
  have h₁ : K.starProjection ∈ N.commutant := by
    apply reducing
    intro b hb x hx a
    exact hx (a * (⟨b,hb⟩ : N.toStarSubalgebra))
  have h₂ : K.starProjection ∈ N := by
    rw [← commutant_commutant N]
    apply reducing
    intro b hb x hx a
    change q.val (a.val (b x)) = 0
    have e := mem_commutant_iff.mp hb
    have ha := DFunLike.congr_fun (e _ a.property) x
    have hq := DFunLike.congr_fun (e _ q.property) (a.val x)
    simp only [mul_apply] at ha hq
    rw [ha,hq,hx a,map_zero]
  refine ⟨⟨_,h₂⟩,Subalgebra.mem_center_iff.mpr (fun b =>
    Subtype.ext (mem_commutant_iff.mp h₁ _ b.property)),
    Subtype.ext (show IsStarProjection K.starProjection from isStarProjection_starProjection).isSelfAdjoint.star_eq,
    Subtype.ext (show IsStarProjection K.starProjection from isStarProjection_starProjection).isIdempotentElem.eq,?_,?_⟩
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Submodule.starProjection_eq_self_iff.mpr
    intro a
    exact congrArg (fun b : N.toStarSubalgebra => b.val x) (h a)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact K.starProjection_apply_mem x (1 : N.toStarSubalgebra)

end
end Microstates.CentralSeparation
