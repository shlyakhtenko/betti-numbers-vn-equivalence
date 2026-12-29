import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace Microstates.DenseImplementation
noncomputable section
variable {A H : Type*} [AddCommGroup A] [Module ℂ A] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

theorem implement (p : A →ₗ[ℂ] H) (hi : Function.Injective p) (hd : DenseRange p)
    (f : A ≃ₗ[ℂ] A) (hn : ∀ x, ‖p (f x)‖ = ‖p x‖) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x, U (p x) = p (f x) := by
  let e := LinearEquiv.ofInjective p hi
  let L : LinearMap.range p →ₗᵢ[ℂ] H := {
    toLinearMap := p.comp (f.toLinearMap.comp e.symm.toLinearMap)
    norm_map' := by
      intro x
      obtain ⟨a,rfl⟩ := e.surjective x
      change ‖p (f (e.symm (e a)))‖ = ‖e a‖
      rw [LinearEquiv.symm_apply_apply]
      exact hn a }
  let T := L.toContinuousLinearMap.extend (LinearMap.range p).subtypeL
  have dense : DenseRange (LinearMap.range p).subtypeL := by
    intro x
    apply closure_mono _ (hd x)
    rintro _ ⟨a,rfl⟩
    exact ⟨e a,rfl⟩
  have agree (x : A) : T (p x) = p (f x) := by
    have h : T ((LinearMap.range p).subtypeL (e x)) = L (e x) :=
      ContinuousLinearMap.extend_eq _ dense isometry_subtype_coe.isUniformInducing _
    change T (p x) = p (f (e.symm (e x))) at h
    rwa [LinearEquiv.symm_apply_apply] at h
  have n (x : H) : ‖T x‖ = ‖x‖ := by
    apply hd.induction_on x (p := fun x => ‖T x‖ = ‖x‖)
    · exact isClosed_eq T.continuous.norm continuous_norm
    · intro a; rw [agree,hn]
  let U : H →ₗᵢ[ℂ] H := { T.toLinearMap with norm_map' := n }
  have surj : Function.Surjective U := by
    intro y
    have c := U.isometry.isClosedEmbedding.isClosed_range
    have h : Set.range p ⊆ Set.range U := by
      rintro _ ⟨a,rfl⟩
      exact ⟨p (f.symm a),(agree _).trans (by rw [LinearEquiv.apply_symm_apply])⟩
    exact closure_minimal h c (hd y)
  exact ⟨LinearIsometryEquiv.ofSurjective U surj,agree⟩

end
end Microstates.DenseImplementation
