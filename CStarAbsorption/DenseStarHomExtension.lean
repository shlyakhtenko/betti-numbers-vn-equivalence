import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Extension of isometric star homomorphisms from dense subalgebras -/
namespace CStarAbsorption

variable {B C : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]
  [ContinuousStar B] [StarModule ℂ B] [NormedRing C] [NormedAlgebra ℂ C] [StarRing C]
  [ContinuousStar C] [StarModule ℂ C] [CompleteSpace C]

noncomputable def denseCoreInclusion (S : StarSubalgebra ℂ B) : S →L[ℂ] B :=
  { S.subtype.toLinearMap with cont := continuous_subtype_val }

noncomputable def isometricStarHomCLM (S : StarSubalgebra ℂ B)
    (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) : S →L[ℂ] C :=
  { f.toLinearMap with cont := hf.continuous }

noncomputable def denseStarHomExtensionCLM (S : StarSubalgebra ℂ B)
    (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) : B →L[ℂ] C :=
  (isometricStarHomCLM S f hf).extend (denseCoreInclusion S)

omit [ContinuousStar B] [ContinuousStar C] [StarModule ℂ C] in
theorem denseStarHomExtensionCLM_apply (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) (a : S) :
    denseStarHomExtensionCLM S f hf a = f a := by
  exact ContinuousLinearMap.extend_eq _ hS isometry_subtype_coe.isUniformInducing a

omit [ContinuousStar B] [ContinuousStar C] [StarModule ℂ C] in
theorem denseStarHomExtensionCLM_mul (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) (a b : B) :
    denseStarHomExtensionCLM S f hf (a * b) =
      denseStarHomExtensionCLM S f hf a * denseStarHomExtensionCLM S f hf b := by
  apply hS.induction_on₂ (p := fun a b => denseStarHomExtensionCLM S f hf (a * b) =
    denseStarHomExtensionCLM S f hf a * denseStarHomExtensionCLM S f hf b) _ _ a b
  · exact isClosed_eq ((denseStarHomExtensionCLM S f hf).continuous.comp continuous_mul)
      (((denseStarHomExtensionCLM S f hf).continuous.comp continuous_fst).mul
        ((denseStarHomExtensionCLM S f hf).continuous.comp continuous_snd))
  · intro x y
    change denseStarHomExtensionCLM S f hf ((x * y : S) : B) =
      denseStarHomExtensionCLM S f hf (x : B) * denseStarHomExtensionCLM S f hf (y : B)
    simp only [denseStarHomExtensionCLM_apply S hS, map_mul]

omit [StarModule ℂ C] in
theorem denseStarHomExtensionCLM_star (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) (a : B) :
    denseStarHomExtensionCLM S f hf (star a) = star (denseStarHomExtensionCLM S f hf a) := by
  refine hS.induction_on a ?_ ?_
  · exact isClosed_eq ((denseStarHomExtensionCLM S f hf).continuous.comp continuous_star)
      ((denseStarHomExtensionCLM S f hf).continuous.star)
  · intro x
    change denseStarHomExtensionCLM S f hf ((star x : S) : B) =
      star (denseStarHomExtensionCLM S f hf (x : B))
    simp only [denseStarHomExtensionCLM_apply S hS, map_star]

noncomputable def denseStarHomExtension (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) : B →⋆ₐ[ℂ] C :=
  { (denseStarHomExtensionCLM S f hf).toLinearMap with
    map_mul' := denseStarHomExtensionCLM_mul S hS f hf
    map_zero' := map_zero (denseStarHomExtensionCLM S f hf)
    map_one' := by
      have h := denseStarHomExtensionCLM_apply S hS f hf 1
      exact h.trans (map_one f)
    commutes' := fun z => by
      have h := denseStarHomExtensionCLM_apply S hS f hf (algebraMap ℂ S z)
      exact h.trans (f.commutes z)
    map_star' := denseStarHomExtensionCLM_star S hS f hf }

omit [StarModule ℂ C] in
theorem denseStarHomExtension_norm (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) (a : B) :
    ‖denseStarHomExtension S hS f hf a‖ = ‖a‖ := by
  refine hS.induction_on a ?_ ?_
  · exact isClosed_eq (denseStarHomExtensionCLM S f hf).continuous.norm continuous_norm
  · intro x
    change ‖denseStarHomExtensionCLM S f hf (x : B)‖ = ‖(x : B)‖
    rw [denseStarHomExtensionCLM_apply S hS]
    simpa only [map_zero, dist_zero_right] using hf.dist_eq x 0

omit [StarModule ℂ C] in
theorem denseStarHomExtension_isometry (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f) :
    Isometry (denseStarHomExtension S hS f hf) := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub,
    denseStarHomExtension_norm S hS f hf]

omit [StarModule ℂ C] in
theorem denseStarHomExtension_trace (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f)
    (τ : B →L[ℂ] ℂ) (σ : C →L[ℂ] ℂ) (hτ : ∀ a : S, σ (f a) = τ a) (a : B) :
    σ (denseStarHomExtension S hS f hf a) = τ a := by
  refine hS.induction_on a ?_ ?_
  · exact isClosed_eq (σ.continuous.comp (denseStarHomExtensionCLM S f hf).continuous)
      τ.continuous
  · intro x
    change σ (denseStarHomExtensionCLM S f hf (x : B)) = τ (x : B)
    rw [denseStarHomExtensionCLM_apply S hS]
    exact hτ x

omit [StarModule ℂ C] in
theorem denseStarHomExtension_unique (S : StarSubalgebra ℂ B)
    (hS : DenseRange S.subtype) (f : S →⋆ₐ[ℂ] C) (hf : Isometry f)
    (g : B →⋆ₐ[ℂ] C) (hg : Continuous g) (heq : ∀ a : S, g a = f a) :
    denseStarHomExtension S hS f hf = g := by
  ext a
  refine hS.induction_on a ?_ ?_
  · exact isClosed_eq (denseStarHomExtensionCLM S f hf).continuous hg
  · intro x
    exact (denseStarHomExtensionCLM_apply S hS f hf x).trans (heq x).symm

end CStarAbsorption
