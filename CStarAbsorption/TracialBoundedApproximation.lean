import CStarAbsorption.TracialClippingNaturality
import CStarAbsorption.TracialSelfAdjointPart

/-! Uniformly bounded replacements of approximants in a star-homomorphism range. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem exists_bounded_selfAdjoint_approximation (φ : FaithfulTracialState B)
    (f : A →⋆ₐ[ℂ] B) (x : A) (y : B) (hy : IsSelfAdjoint y) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 3 * ‖y‖ ∧
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (f a - y)‖ ≤
        ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (f x - y)‖ := by
  let p : A := selfAdjointPart ℝ x
  have hp : IsSelfAdjoint p := (selfAdjointPart ℝ x).property
  refine ⟨selfAdjointClip ‖y‖ p, selfAdjointClip_isSelfAdjoint _ (norm_nonneg _) _,
    selfAdjointClip_norm_le _ (norm_nonneg _) _, ?_⟩
  rw [starAlgHom_selfAdjointClip f _ p hp]
  exact (selfAdjointClip_l2_le_at_norm φ (f p) y (hp.map f) hy).trans
    (by simpa only [p, starAlgHom_selfAdjointPart] using
      tracePreHilbert_selfAdjointPart_sub_norm_le φ (f x) y hy)

theorem exists_bounded_approximation_of_l2_dense (φ : FaithfulTracialState B)
    (f : A →⋆ₐ[ℂ] B)
    (hdense : ∀ y : B, ∀ ε : ℝ, 0 < ε → ∃ x : A,
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (f x - y)‖ < ε)
    (y : B) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ 6 * ‖y‖ ∧
      ‖tracePreHilbertEquiv (faithfulTraceOfState φ) (f a - y)‖ < ε := by
  let p : B := selfAdjointPart ℝ y
  let q : B := selfAdjointPart ℝ (-Complex.I • y)
  obtain ⟨x, hx⟩ := hdense p (ε / 2) (by positivity)
  obtain ⟨z, hz⟩ := hdense q (ε / 2) (by positivity)
  obtain ⟨a, _, ha, hea⟩ := exists_bounded_selfAdjoint_approximation φ f x p
    (selfAdjointPart ℝ y).property
  obtain ⟨b, _, hb, heb⟩ := exists_bounded_selfAdjoint_approximation φ f z q
    (selfAdjointPart ℝ (-Complex.I • y)).property
  have hp : ‖p‖ ≤ ‖y‖ := selfAdjointPart_norm_le y
  have hq : ‖q‖ ≤ ‖y‖ := by
    simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using
      selfAdjointPart_norm_le (-Complex.I • y)
  refine ⟨a + Complex.I • b, ?_, ?_⟩
  · have h := norm_add_le a (Complex.I • b)
    rw [norm_smul, Complex.norm_I, one_mul] at h
    linarith
  · have he : f (a + Complex.I • b) - y = (f a - p) + Complex.I • (f b - q) := by
      rw [map_add, map_smul]
      have hdecomp : p + Complex.I • q = y := selfAdjointPart_complex_decomposition y
      rw [← hdecomp, smul_sub]
      abel
    rw [he, map_add, map_smul]
    have h := norm_add_le
      (tracePreHilbertEquiv (faithfulTraceOfState φ) (f a - p))
      (Complex.I • tracePreHilbertEquiv (faithfulTraceOfState φ) (f b - q))
    rw [norm_smul, Complex.norm_I, one_mul] at h
    linarith

end CStarAbsorption
