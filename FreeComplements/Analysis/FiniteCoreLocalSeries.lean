import CStarAbsorption.TracialSourceLocalHom
import CStarAbsorption.DenseStarHomExtension
import CStarAbsorption.SeriesComposition

/-!
# Convergent local maps for arbitrary finite polynomial-core derivations

Generic algebraic star derivations with zero trace yield actual trace-preserving
isometric local series maps. Finite generation proves their common positive
radius. Dense extension and the absolute double-series identity give local
composition without a coarse-derivation form or boundedness premise on D.
These are supporting results; global/source normal-flow assembly is separate.
-/

namespace FreeComplements
open CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
variable (τ : FaithfulTracialState C) (S : StarSubalgebra ℂ C)

noncomputable def finiteTraceCLM : C →L[ℂ] ℂ :=
  { τ.positiveMap.toLinearMap with cont := map_continuous τ.positiveMap }

noncomputable def finiteCoreInclusion : S →ₗᵢ[ℂ] C where
  toLinearMap := S.subtype.toLinearMap
  norm_map' _ := rfl

noncomputable def finiteCoreLocalHom (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a)) (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) : S →⋆ₐ[ℂ] C :=
  ambientDerivationSeriesStarAlgHom D hD hstar (finiteCoreInclusion S)
    (fun _ _ => rfl) rfl (fun _ => rfl) t hsum

theorem finiteCoreLocalHom_trace (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (htrace : ∀ a, τ.positiveMap (D a : C) = 0) (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) (a : S) :
    τ.positiveMap (finiteCoreLocalHom S D hD hstar t hsum a) = τ.positiveMap (a : C) := by
  change finiteTraceCLM τ (ambientDerivationSeries D (finiteCoreInclusion S) (t : ℂ) a) =
    finiteTraceCLM τ (finiteCoreInclusion S a)
  exact ambientDerivationSeries_trace D (finiteCoreInclusion S) (finiteTraceCLM τ)
    htrace (t : ℂ) a (hsum a)

theorem finiteCoreLocalHom_square_moments (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (htrace : ∀ a, τ.positiveMap (D a : C) = 0) (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) (a : S) (n : ℕ) :
    τ.positiveMap ((star (finiteCoreLocalHom S D hD hstar t hsum a) *
      finiteCoreLocalHom S D hD hstar t hsum a) ^ n) =
        τ.positiveMap (((star a * a) ^ n : S) : C) := by
  simpa only [map_pow, map_mul, map_star] using
    finiteCoreLocalHom_trace τ S D hD hstar htrace t hsum ((star a * a) ^ n)

theorem finiteCoreLocalHom_norm (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (htrace : ∀ a, τ.positiveMap (D a : C) = 0) (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) (a : S) :
    ‖finiteCoreLocalHom S D hD hstar t hsum a‖ = ‖a‖ := by
  have h01 : (0 : C) ≠ 1 := by
    intro hzero
    have hn := τ.normalized
    rw [← hzero, map_zero] at hn
    exact zero_ne_one hn
  letI : Nontrivial C := nontrivial_of_ne 0 1 h01
  change ‖finiteCoreLocalHom S D hD hstar t hsum a‖ = ‖(a : C)‖
  apply faithfulState_norm_eq_of_square_moments τ
  intro n
  exact finiteCoreLocalHom_square_moments τ S D hD hstar htrace t hsum a n

theorem finiteCoreLocalHom_isometry (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (htrace : ∀ a, τ.positiveMap (D a : C) = 0) (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) : Isometry (finiteCoreLocalHom S D hD hstar t hsum) := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub,
    finiteCoreLocalHom_norm τ S D hD hstar htrace t hsum]

omit [StarOrderedRing C] in
theorem finiteCoreDerivation_commonRadius (τ : FaithfulTracialState C)
    (S : StarSubalgebra ℂ C)
    (hfg : ∃ s : Set S, s.Finite ∧ Algebra.adjoin ℂ s = ⊤)
    (D : S →ₗ[ℂ] S) (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : S, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun k => ‖(z ^ k / (k.factorial : ℂ)) • (D : S → S)^[k] a‖) := by
  have h01 : (0 : C) ≠ 1 := by
    intro hzero
    have hn := τ.normalized
    rw [← hzero, map_zero] at hn
    exact zero_ne_one hn
  letI : Nontrivial C := nontrivial_of_ne 0 1 h01
  exact existsFiniteSetGenerated_derivation_normSeries hfg D hD

variable (hS : DenseRange S.subtype) (D : S →ₗ[ℂ] S)
  (hD : ∀ a b, D (a * b) = a * D b + D a * b)
  (hstar : ∀ a, D (star a) = star (D a))
  (htrace : ∀ a, τ.positiveMap (D a : C) = 0)

noncomputable def finiteCoreLocalExtension (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) : C →⋆ₐ[ℂ] C :=
  denseStarHomExtension S hS (finiteCoreLocalHom S D hD hstar t hsum)
    (finiteCoreLocalHom_isometry τ S D hD hstar htrace t hsum)

theorem finiteCoreLocalExtension_apply (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) (a : S) :
    finiteCoreLocalExtension τ S hS D hD hstar htrace t hsum (a : C) =
      ambientDerivationSeries D (finiteCoreInclusion S) (t : ℂ) a :=
  denseStarHomExtensionCLM_apply S hS _ _ a

theorem finiteCoreLocalExtension_isometry (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) :
    Isometry (finiteCoreLocalExtension τ S hS D hD hstar htrace t hsum) :=
  denseStarHomExtension_isometry S hS _ _

theorem finiteCoreLocalExtension_trace (t : ℝ)
    (hsum : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖)) (a : C) :
    τ.positiveMap (finiteCoreLocalExtension τ S hS D hD hstar htrace t hsum a) =
      τ.positiveMap a := by
  change finiteTraceCLM τ
    (finiteCoreLocalExtension τ S hS D hD hstar htrace t hsum a) = finiteTraceCLM τ a
  exact denseStarHomExtension_trace S hS _ _ (finiteTraceCLM τ) (finiteTraceCLM τ)
    (finiteCoreLocalHom_trace τ S D hD hstar htrace t hsum) a

include hS hD hstar htrace in
theorem finiteCoreLocalMaps_exists
    (hfg : ∃ s : Set S, s.Finite ∧ Algebra.adjoin ℂ s = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r →
      ∃ F : C →⋆ₐ[ℂ] C, Isometry F ∧
        (∀ a : C, τ.positiveMap (F a) = τ.positiveMap a) ∧
        ∀ a : S, F (a : C) = ambientDerivationSeries D (finiteCoreInclusion S) (t : ℂ) a := by
  obtain ⟨r, hr, hsum⟩ := finiteCoreDerivation_commonRadius τ S hfg D hD
  refine ⟨r, hr, ?_⟩
  intro t ht
  have hz : ‖(t : ℂ)‖ < r := by simpa using ht
  let h := fun a => hsum a (t : ℂ) hz
  exact ⟨finiteCoreLocalExtension τ S hS D hD hstar htrace t h,
    finiteCoreLocalExtension_isometry τ S hS D hD hstar htrace t h,
    finiteCoreLocalExtension_trace τ S hS D hD hstar htrace t h,
    finiteCoreLocalExtension_apply τ S hS D hD hstar htrace t h⟩

theorem finiteCoreLocalExtension_comp (s t : ℝ)
    (hs : ∀ a, Summable (fun k => ‖((s : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖))
    (ht : ∀ a, Summable (fun k => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖))
    (hst : ∀ a, Summable (fun k => ‖(((s + t : ℝ) : ℂ) ^ k / (k.factorial : ℂ)) •
      (D : S → S)^[k] a‖))
    (hr : ∀ a : S, Summable (fun n => (|s| + |t|) ^ n / (n.factorial : ℝ) *
      ‖(D ^ n) a‖)) (a : C) :
    finiteCoreLocalExtension τ S hS D hD hstar htrace t ht
      (finiteCoreLocalExtension τ S hS D hD hstar htrace s hs a) =
        finiteCoreLocalExtension τ S hS D hD hstar htrace (s + t) hst a := by
  let F : C →L[ℂ] C :=
    { (finiteCoreLocalExtension τ S hS D hD hstar htrace t ht).toLinearMap with
      cont := (finiteCoreLocalExtension_isometry τ S hS D hD hstar htrace t ht).continuous }
  refine hS.induction_on a ?_ ?_
  · exact isClosed_eq
      (F.continuous.comp
        (finiteCoreLocalExtension_isometry τ S hS D hD hstar htrace s hs).continuous)
      (finiteCoreLocalExtension_isometry τ S hS D hD hstar htrace (s + t) hst).continuous
  · intro b
    change F (finiteCoreLocalExtension τ S hS D hD hstar htrace s hs (b : C)) =
      finiteCoreLocalExtension τ S hS D hD hstar htrace (s + t) hst (b : C)
    rw [finiteCoreLocalExtension_apply, finiteCoreLocalExtension_apply]
    refine Eq.trans ?_ (congrArg
      (fun z => ambientDerivationSeries D (finiteCoreInclusion S) z b)
      (Complex.ofReal_add s t).symm)
    apply ambientDerivationSeries_comp D (finiteCoreInclusion S) F (t : ℂ) (s : ℂ) _ b (hs b)
    · simpa only [Complex.norm_real, Real.norm_eq_abs] using hr b
    · intro c
      exact finiteCoreLocalExtension_apply τ S hS D hD hstar htrace t ht c

end FreeComplements
