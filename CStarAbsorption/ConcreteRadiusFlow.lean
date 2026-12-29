import CStarAbsorption.ConcreteLocalComposition

/-! # Uniform local flow and inverses inside the analytic radius -/
namespace CStarAbsorption
open Complementation

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

variable (hρ : DenseRange ρ)

variable (r : ℝ)
variable (hsum : ∀ a : ConcreteExtensionCore G ρ, ∀ z : ℂ, ‖z‖ < r →
  Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) •
    (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))

noncomputable def concreteRadiusMap (t : ℝ) :
    extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G := by
  classical
  exact if h : |t| < r then
    concreteLocalExtension G ρ δ ξ hreal hconj hρ t
      (fun a => hsum a (t : ℂ) (by simpa using h))
    else StarAlgHom.id ℂ _

theorem concreteRadiusMap_apply (t : ℝ) (ht : |t| < r) (a : ConcreteExtensionCore G ρ) :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t a =
      ambientDerivationSeries (concreteCoreDerivation G ρ δ ξ hreal hconj)
        (concreteCoreIsometry G ρ) (t : ℂ) a := by
  rw [concreteRadiusMap, dif_pos ht]
  exact concreteLocalExtension_apply G ρ δ ξ hreal hconj hρ t _ a

theorem concreteRadiusMap_isometry (t : ℝ) :
    Isometry (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t) := by
  classical
  unfold concreteRadiusMap
  split
  · exact concreteLocalExtension_isometry G ρ δ ξ hreal hconj hρ t _
  · exact isometry_id

theorem concreteRadiusMap_trace (t : ℝ) (a : extensionAlgebra G) :
    extensionState G (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t a) =
      extensionState G a := by
  classical
  unfold concreteRadiusMap
  split
  · exact concreteLocalExtension_trace G ρ δ ξ hreal hconj hρ t _ a
  · rfl

theorem concreteRadiusMap_zero (hr : 0 < r) (a : extensionAlgebra G) :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum 0 a = a := by
  refine (concreteCore_inclusion_dense G ρ hρ).induction_on a ?_ ?_
  · exact isClosed_eq
      (concreteRadiusMap_isometry G ρ δ ξ hreal hconj hρ r hsum 0).continuous continuous_id
  · intro b
    change concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum 0 (b : extensionAlgebra G) = _
    rw [concreteRadiusMap_apply G ρ δ ξ hreal hconj hρ r hsum 0 (by simpa using hr)]
    exact ambientDerivationSeries_at_zero _ _ b

theorem concreteRadiusMap_comp (s t : ℝ) (hst : |s| + |t| < r)
    (a : extensionAlgebra G) :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t
      (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum s a) =
        concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum (s + t) a := by
  have hs : |s| < r := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg t)) hst
  have ht : |t| < r := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg s)) hst
  have hst' : |s + t| < r := lt_of_le_of_lt (abs_add_le s t) hst
  simp only [concreteRadiusMap, dif_pos hs, dif_pos ht, dif_pos hst']
  apply concreteLocalExtension_comp G ρ δ ξ hreal hconj hρ s t _ _ _ _ a
  intro b
  have h := hsum b ((|s| + |t| : ℝ) : ℂ) (by
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t))] using hst)
  simpa only [norm_smul, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t)), Module.End.pow_apply] using h

theorem concreteRadiusMap_neg_cancel (t : ℝ) (ht : 2 * |t| < r)
    (a : extensionAlgebra G) :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum (-t)
      (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t a) = a := by
  have hr : 0 < r := lt_of_le_of_lt (by positivity) ht
  have h : |t| + |-t| < r := by simpa only [abs_neg, two_mul] using ht
  rw [concreteRadiusMap_comp G ρ δ ξ hreal hconj hρ r hsum t (-t) h,
    add_neg_cancel, concreteRadiusMap_zero G ρ δ ξ hreal hconj hρ r hsum hr]

theorem concreteRadiusMap_cancel_neg (t : ℝ) (ht : 2 * |t| < r)
    (a : extensionAlgebra G) :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t
      (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum (-t) a) = a := by
  have h := concreteRadiusMap_neg_cancel G ρ δ ξ hreal hconj hρ r hsum (-t)
    (by simpa only [abs_neg] using ht) a
  simpa only [neg_neg] using h

noncomputable def concreteRadiusEquiv (t : ℝ) (ht : 2 * |t| < r) :
    extensionAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G :=
  StarAlgEquiv.ofBijective (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t)
    ⟨(concreteRadiusMap_isometry G ρ δ ξ hreal hconj hρ r hsum t).injective,
      fun a => ⟨concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum (-t) a,
        concreteRadiusMap_cancel_neg G ρ δ ξ hreal hconj hρ r hsum t ht a⟩⟩

include hρ in
theorem concreteLocalEquiv_exists (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ s = ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ e : extensionAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G,
        Isometry e ∧ (∀ a, extensionState G (e a) = extensionState G a) ∧
        ∀ a : ConcreteExtensionCore G ρ, e a =
          ambientDerivationSeries (concreteCoreDerivation G ρ δ ξ hreal hconj)
            (concreteCoreIsometry G ρ) (t : ℂ) a := by
  obtain ⟨r, hr, hsum⟩ := concreteCoreDerivation_commonRadius G ρ δ ξ hreal hconj s hs hgen
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro t ht
  have ht2 : 2 * |t| < r := by linarith
  have htr : |t| < r := lt_trans ht (half_lt_self hr)
  refine ⟨concreteRadiusEquiv G ρ δ ξ hreal hconj hρ r hsum t ht2, ?_, ?_, ?_⟩
  · exact concreteRadiusMap_isometry G ρ δ ξ hreal hconj hρ r hsum t
  · exact concreteRadiusMap_trace G ρ δ ξ hreal hconj hρ r hsum t
  · exact concreteRadiusMap_apply G ρ δ ξ hreal hconj hρ r hsum t htr

end CStarAbsorption
