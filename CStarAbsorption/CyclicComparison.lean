import CStarAbsorption.FaithfulRealization
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Algebra.StarSubalgebra

/-! # Spatial comparison of cyclic algebra representations -/
namespace CStarAbsorption

variable {A B H K : Type*}
  [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] [StarRing A] [StarRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def cyclicEvaluation (ρ : A →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : A →ₗ[ℂ] H where
  toFun a := ρ a Ω
  map_add' a b := by simp
  map_smul' c a := by simp

variable (e : A ≃⋆ₐ[ℂ] B)
  (ρ : A →ₐ[ℂ] (H →L[ℂ] H)) (σ : B →ₐ[ℂ] (K →L[ℂ] K)) (Ω : H) (Ξ : K)
  (hρ : DenseRange (cyclicEvaluation ρ Ω)) (hσ : DenseRange (cyclicEvaluation σ Ξ))
  (hinner : ∀ a, inner ℂ (σ (e a) Ξ) (σ (e a) Ξ) = inner ℂ (ρ a Ω) (ρ a Ω))

omit [CompleteSpace H] [CompleteSpace K] in
include hinner in
theorem cyclicComparison_norm (a : A) : ‖cyclicEvaluation σ Ξ (e a)‖ =
    ‖cyclicEvaluation ρ Ω a‖ := by
  change ‖σ (e a) Ξ‖ = ‖ρ a Ω‖
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hinner a]

noncomputable def cyclicComparison : H ≃ₗᵢ[ℂ] K :=
  e.toAlgEquiv.toLinearEquiv.extendOfIsometry (cyclicEvaluation ρ Ω)
    (cyclicEvaluation σ Ξ) hρ hσ (cyclicComparison_norm e ρ σ Ω Ξ hinner)

theorem cyclicComparison_evaluation (a : A) :
    cyclicComparison e ρ σ Ω Ξ hρ hσ hinner (cyclicEvaluation ρ Ω a) =
      cyclicEvaluation σ Ξ (e a) :=
  e.toAlgEquiv.toLinearEquiv.extendOfIsometry_eq (cyclicEvaluation ρ Ω)
    (cyclicEvaluation σ Ξ) hρ hσ (cyclicComparison_norm e ρ σ Ω Ξ hinner) a

theorem cyclicComparison_intertwines (a : A) (x : H) :
    cyclicComparison e ρ σ Ω Ξ hρ hσ hinner (ρ a x) =
      σ (e a) (cyclicComparison e ρ σ Ω Ξ hρ hσ hinner x) := by
  apply congrFun (hρ.equalizer
    ((cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).continuous.comp (ρ a).continuous)
    ((σ (e a)).continuous.comp
      (cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).continuous) ?_) x
  funext b
  dsimp only [Function.comp_apply]
  change cyclicComparison e ρ σ Ω Ξ hρ hσ hinner (ρ a (cyclicEvaluation ρ Ω b)) = _
  have hmul : ρ a (cyclicEvaluation ρ Ω b) = cyclicEvaluation ρ Ω (a * b) := by
    simp [cyclicEvaluation]
  rw [hmul]
  rw [cyclicComparison_evaluation, cyclicComparison_evaluation]
  simp [cyclicEvaluation, map_mul]

theorem cyclicComparison_spatial (a : A) :
    σ (e a) = (cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).conjStarAlgEquiv (ρ a) := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.apply_symm_apply] using
    (cyclicComparison_intertwines e ρ σ Ω Ξ hρ hσ hinner a
      ((cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).symm x)).symm

include hρ hσ hinner in
theorem cyclicComparison_operator_norm (a : A) : ‖σ (e a)‖ = ‖ρ a‖ := by
  rw [cyclicComparison_spatial e ρ σ Ω Ξ hρ hσ hinner]
  exact StarAlgEquiv.norm_map _ _

theorem cyclicComparison_vacuum :
    cyclicComparison e ρ σ Ω Ξ hρ hσ hinner Ω = Ξ := by
  simpa [cyclicEvaluation] using
    cyclicComparison_evaluation e ρ σ Ω Ξ hρ hσ hinner (1 : A)

theorem cyclicComparison_image_range :
    (cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).conjStarAlgEquiv '' Set.range ρ =
      Set.range σ := by
  ext T
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨e a, cyclicComparison_spatial e ρ σ Ω Ξ hρ hσ hinner a⟩
  · rintro ⟨b, rfl⟩
    refine ⟨ρ (e.symm b), ⟨e.symm b, rfl⟩, ?_⟩
    simpa only [e.apply_symm_apply] using
      (cyclicComparison_spatial e ρ σ Ω Ξ hρ hσ hinner (e.symm b)).symm

/-- Spatial conjugation identifies the operator-norm closures of the images. -/
theorem cyclicComparison_image_closure :
    (cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).conjStarAlgEquiv ''
      closure (Set.range ρ) = closure (Set.range σ) := by
  let c := (cyclicComparison e ρ σ Ω Ξ hρ hσ hinner).conjStarAlgEquiv
  let ch : (H →L[ℂ] H) ≃ₜ (K →L[ℂ] K) :=
    { c.toAlgEquiv.toEquiv with
      continuous_toFun := (StarAlgEquiv.isometry c).continuous
      continuous_invFun := (StarAlgEquiv.isometry c.symm).continuous }
  change ch '' closure (Set.range ρ) = _
  rw [ch.image_closure]
  change closure (c '' Set.range ρ) = _
  rw [cyclicComparison_image_range e ρ σ Ω Ξ hρ hσ hinner]

/-- Equality of vacuum states supplies the norm hypothesis for cyclic comparison. -/
theorem cyclicComparison_inner_of_state
    (ρs : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σs : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hstate : ∀ a, inner ℂ Ξ (σs (e a) Ξ) = inner ℂ Ω (ρs a Ω)) (a : A) :
    inner ℂ (σs (e a) Ξ) (σs (e a) Ξ) = inner ℂ (ρs a Ω) (ρs a Ω) := by
  simpa only [map_mul, map_star, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] using
    hstate (star a * a)

noncomputable def operatorSubalgebraEquivOfImage
    (c : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : StarSubalgebra ℂ (K →L[ℂ] K))
    (h : c '' (S : Set (H →L[ℂ] H)) = (T : Set (K →L[ℂ] K))) : S ≃⋆ₐ[ℂ] T := by
  let f : S →⋆ₐ[ℂ] T :=
    (((c : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K))).comp S.subtype).codRestrict T
      (fun a => by
        change c a ∈ (T : Set (K →L[ℂ] K))
        rw [← h]
        exact ⟨a, a.property, rfl⟩)
  apply StarAlgEquiv.ofBijective f
  constructor
  · intro a b hab
    exact Subtype.ext (c.injective (congrArg Subtype.val hab))
  · intro b
    have hb : (b : K →L[ℂ] K) ∈ c '' (S : Set (H →L[ℂ] H)) := by
      rw [h]
      exact b.property
    obtain ⟨a, ha, heq⟩ := hb
    exact ⟨⟨a, ha⟩, Subtype.ext heq⟩

/-- The actual star-isomorphism of the closed represented algebras. -/
noncomputable def cyclicComparison_closureEquiv
    (ρs : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σs : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hdρ : DenseRange (cyclicEvaluation ρs.toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation σs.toAlgHom Ξ))
    (hstate : ∀ a, inner ℂ Ξ (σs (e a) Ξ) = inner ℂ Ω (ρs a Ω)) :
    ρs.range.topologicalClosure ≃⋆ₐ[ℂ] σs.range.topologicalClosure :=
  operatorSubalgebraEquivOfImage
    (cyclicComparison e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
      (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate)).conjStarAlgEquiv
    _ _ (cyclicComparison_image_closure e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
      (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate))

theorem cyclicComparison_closureEquiv_evaluation
    (ρs : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σs : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hdρ : DenseRange (cyclicEvaluation ρs.toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation σs.toAlgHom Ξ))
    (hstate : ∀ a, inner ℂ Ξ (σs (e a) Ξ) = inner ℂ Ω (ρs a Ω)) (a : A) :
    (cyclicComparison_closureEquiv e Ω Ξ ρs σs hdρ hdσ hstate
      ⟨ρs a, subset_closure ⟨a, rfl⟩⟩ : K →L[ℂ] K) = σs (e a) := by
  change (cyclicComparison e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
    (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate)).conjStarAlgEquiv (ρs a) = _
  exact (cyclicComparison_spatial e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
    (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate) a).symm

theorem cyclicComparison_closureEquiv_apply
    (ρs : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σs : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hdρ : DenseRange (cyclicEvaluation ρs.toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation σs.toAlgHom Ξ))
    (hstate : ∀ a, inner ℂ Ξ (σs (e a) Ξ) = inner ℂ Ω (ρs a Ω))
    (x : ρs.range.topologicalClosure) :
    (cyclicComparison_closureEquiv e Ω Ξ ρs σs hdρ hdσ hstate x : K →L[ℂ] K) =
      (cyclicComparison e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
        (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate)).conjStarAlgEquiv x := rfl

theorem cyclicComparison_closureEquiv_state
    (ρs : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σs : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hdρ : DenseRange (cyclicEvaluation ρs.toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation σs.toAlgHom Ξ))
    (hstate : ∀ a, inner ℂ Ξ (σs (e a) Ξ) = inner ℂ Ω (ρs a Ω))
    (x : ρs.range.topologicalClosure) :
    inner ℂ Ξ ((cyclicComparison_closureEquiv e Ω Ξ ρs σs hdρ hdσ hstate x : K →L[ℂ] K) Ξ) =
      inner ℂ Ω ((x : H →L[ℂ] H) Ω) := by
  let U := cyclicComparison e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
    (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate)
  have hv : U Ω = Ξ := cyclicComparison_vacuum e ρs.toAlgHom σs.toAlgHom Ω Ξ hdρ hdσ
    (cyclicComparison_inner_of_state e Ω Ξ ρs σs hstate)
  change inner ℂ Ξ (U ((x : H →L[ℂ] H) (U.symm Ξ))) = _
  rw [← hv, U.symm_apply_apply]
  exact U.inner_map_map Ω ((x : H →L[ℂ] H) Ω)

end CStarAbsorption
