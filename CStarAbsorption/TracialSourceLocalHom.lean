import CStarAbsorption.TracialSourceRadius
import CStarAbsorption.SeriesMultiplicativity
import CStarAbsorption.FaithfulMomentNorm
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! Trace-preserving isometric local series in the general source algebra. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A C : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

noncomputable def faithfulSourceTraceCLM (τ : FaithfulTracialState C) : C →L[ℂ] ℂ :=
  { τ.positiveMap.toLinearMap with cont := map_continuous τ.positiveMap }

noncomputable def tracialSourceCoreIsometry (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) : TracialSourceCore i j →ₗᵢ[ℂ] C where
  toLinearMap := (tracialSourceEvaluation i j).range.subtype.toLinearMap
  norm_map' _ := rfl

theorem tracialSourceCoreIsometry_star (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (a : TracialSourceCore i j) :
    tracialSourceCoreIsometry i j (star a) = star (tracialSourceCoreIsometry i j a) := rfl

variable (τ : FaithfulTracialState C) (i : A →⋆ₐ[ℂ] C)
  (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
  (hf : FreeFactorFamily
    (fun b : Bool => if b then j.range.toSubalgebra else i.range.toSubalgebra)
    τ.positiveMap.toLinearMap)
  (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
  (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A (τ.positiveMap.toLinearMap.comp i.toLinearMap) δ ξ)

noncomputable def tracialSourceCoreLocalHom (t : ℝ)
    (h : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖)) :
    TracialSourceCore i j →⋆ₐ[ℂ] C :=
  ambientDerivationSeriesStarAlgHom (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj)
    (tracialSourceCoreDerivation_leibniz τ i j hf hj δ ξ hreal hconj)
    (tracialSourceCoreDerivation_star τ i j hf hj δ ξ hreal hconj) (tracialSourceCoreIsometry i j)
    (fun _ _ => rfl) rfl (tracialSourceCoreIsometry_star i j) t h

theorem tracialSourceCoreLocalHom_trace (t : ℝ)
    (h : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖))
    (a : TracialSourceCore i j) :
    (faithfulSourceTraceCLM τ) (tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h a) = tracialSourceCoreTrace τ i j a := by
  apply ambientDerivationSeries_trace (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj)
    (tracialSourceCoreIsometry i j) ((faithfulSourceTraceCLM τ)) ?_ (t : ℂ) a (h a)
  intro b
  exact tracialSourceCoreDerivation_divergence τ i j hf hj δ ξ hreal hconj b

theorem tracialSourceCoreLocalHom_square_moments (t : ℝ)
    (h : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖))
    (a : TracialSourceCore i j) (n : ℕ) :
    (faithfulSourceTraceCLM τ) ((star (tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h a) *
      tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h a) ^ n) =
      tracialSourceCoreTrace τ i j ((star a * a) ^ n) := by
  simpa only [map_pow, map_mul, map_star] using
    tracialSourceCoreLocalHom_trace τ i j hf hj δ ξ hreal hconj t h ((star a * a) ^ n)

theorem tracialSourceCoreLocalHom_injective (t : ℝ)
    (h : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖)) :
    Function.Injective (tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply tracialSourceCoreTrace_faithful τ i j (a - b)
  rw [← tracialSourceCoreLocalHom_trace τ i j hf hj δ ξ hreal hconj t h,
    map_mul, map_star, map_sub, hab, sub_self, star_zero, mul_zero, map_zero]

theorem tracialSourceCoreLocalHom_norm (t : ℝ)
    (h : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖))
    (a : TracialSourceCore i j) :
    ‖tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h a‖ = ‖a‖ := by
  change ‖tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h a‖ = ‖tracialSourceCoreIsometry i j a‖
  have h01 : (0 : C) ≠ 1 := by
    intro hzero
    have hn := τ.normalized
    rw [← hzero, map_zero] at hn
    exact zero_ne_one hn
  letI : Nontrivial C := nontrivial_of_ne 0 1 h01
  apply faithfulState_norm_eq_of_square_moments τ
  intro n
  exact tracialSourceCoreLocalHom_square_moments τ i j hf hj δ ξ hreal hconj t h a n

theorem tracialSourceCoreLocalHom_isometry (t : ℝ)
    (h : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj : _ → _)^[k] a‖)) :
    Isometry (tracialSourceCoreLocalHom τ i j hf hj δ ξ hreal hconj t h) := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub,
    tracialSourceCoreLocalHom_norm τ i j hf hj δ ξ hreal hconj t h]

end CStarAbsorption
