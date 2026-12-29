import FreeComplements.Operator.TraceGramPolynomials
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # F03: continuous functional calculus and cutoff trace distributions -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem positiveFunctional_continuous (τ : B →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a) :
    Continuous τ := by
  let φ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ τ hpos
  exact map_continuous φ

theorem compact_real_polynomials_dense (s : Set ℝ) [CompactSpace s] :
    DenseRange (Polynomial.toContinuousMapOnAlgHom s) := by
  rw [DenseRange, dense_iff_closure_eq, ← polynomialFunctions_coe]
  exact congrArg (fun a : Subalgebra ℝ C(s, ℝ) => (a : Set C(s, ℝ)))
    (polynomialFunctions.topologicalClosure s)

omit [PartialOrder B] [StarOrderedRing B] in
theorem cfcSuperset_polynomial (X : B) (hX : IsSelfAdjoint X) (s : Set ℝ)
    (hs : spectrum ℝ X ⊆ s) (q : Polynomial ℝ) :
    cfcHomSuperset hX hs (Polynomial.toContinuousMapOnAlgHom s q) = Polynomial.aeval X q := by
  have h : (cfcHomSuperset hX hs).toAlgHom.comp (Polynomial.toContinuousMapOnAlgHom s) =
      Polynomial.aeval X := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom,
      Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_X_eq_restrict_id,
      cfcHomSuperset_id, Polynomial.aeval_X]
  exact DFunLike.congr_fun h q

omit [PartialOrder B] [StarOrderedRing B] in
theorem cfcSuperset_restrict (X : B) (hX : IsSelfAdjoint X) (s : Set ℝ)
    (hs : spectrum ℝ X ⊆ s) (f : ℝ → ℝ) (hf : Continuous f) :
    cfcHomSuperset hX hs ((⟨f, hf⟩ : C(ℝ, ℝ)).restrict s) = cfc f X := by
  rw [cfcHomSuperset_apply, cfc_apply f X hX hf.continuousOn]
  rfl

omit [PartialOrder B] [StarOrderedRing B] in
theorem continuousFunctional_eq_of_polynomials (τ : B → ℂ) (hτ : Continuous τ)
    (X Y : B) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (s : Set ℝ) [CompactSpace s] (hsX : spectrum ℝ X ⊆ s) (hsY : spectrum ℝ Y ⊆ s)
    (hm : ∀ q : Polynomial ℝ, τ (Polynomial.aeval X q) = τ (Polynomial.aeval Y q))
    (f : C(s, ℝ)) : τ (cfcHomSuperset hX hsX f) = τ (cfcHomSuperset hY hsY f) := by
  refine (compact_real_polynomials_dense s).induction_on f ?_ ?_
  · exact isClosed_eq (hτ.comp (cfcHomSuperset_continuous hX hsX))
      (hτ.comp (cfcHomSuperset_continuous hY hsY))
  · intro q
    rw [cfcSuperset_polynomial X hX s hsX q, cfcSuperset_polynomial Y hY s hsY q]
    exact hm q

theorem tracialFunctional_gram_cfc (τ : B →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Y : B) (f : ℝ → ℝ) (hf : Continuous f) :
    τ (cfc f (Y * star Y)) = τ (cfc f (star Y * Y)) := by
  let s := spectrum ℝ (Y * star Y) ∪ spectrum ℝ (star Y * Y)
  letI hs : CompactSpace s := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact (𝕜 := ℝ) (Y * star Y)).union
      (spectrum.isCompact (𝕜 := ℝ) (star Y * Y)))
  have hX : IsSelfAdjoint (Y * star Y) := .of_nonneg (mul_star_self_nonneg Y)
  have hZ : IsSelfAdjoint (star Y * Y) := .of_nonneg (star_mul_self_nonneg Y)
  have hsX : spectrum ℝ (Y * star Y) ⊆ s := Set.subset_union_left
  have hsZ : spectrum ℝ (star Y * Y) ⊆ s := Set.subset_union_right
  have h := continuousFunctional_eq_of_polynomials τ (positiveFunctional_continuous τ hpos)
    _ _ hX hZ s hsX hsZ (tracialFunctional_gram_polynomial τ hτ Y)
    ((⟨f, hf⟩ : C(ℝ, ℝ)).restrict s)
  simpa only [cfcSuperset_restrict] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance vonNeumannClosed (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V

local instance vonNeumannOrder (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem closedCutoffApprox_val (V : VonNeumannAlgebra H) (X : V.toStarSubalgebra)
    (hX : 0 ≤ X) (t : ℝ) (j : ℕ) :
    (closedCutoffApprox X t j).val = closedCutoffApprox X.val t j := by
  exact V.toStarSubalgebra.subtype.map_cfc (closedCutoffScalar j t) X
    (closedCutoffScalar_continuous j t).continuousOn (by fun_prop)
    (IsSelfAdjoint.of_nonneg hX) (IsSelfAdjoint.of_nonneg hX)

theorem closedCutoffApprox_normal_functional_tendsto (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ)
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (X : V.toStarSubalgebra) (hX : 0 ≤ X) (t : ℝ) :
    Tendsto (fun j => τ (closedCutoffApprox X t j)) atTop
      (𝓝 (τ ⟨closedCutoffLimit X.val t, closedCutoffLimit_mem V X.val X.property t⟩)) := by
  obtain ⟨S, _, _, hS, hτ⟩ := vonNeumann_antitone_normal_functional_limit V τ hnormal
    (closedCutoffApprox X t) 1 (closedCutoffApprox_nonneg X t)
    (closedCutoffApprox_antitone X t) (fun j => by
      simpa only [closedCutoffApprox_val V X hX, one_smul] using
        (closedCutoffApprox_le_one X.val t j))
  have heq : S = ⟨closedCutoffLimit X.val t, closedCutoffLimit_mem V X.val X.property t⟩ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have hs := hS x
    simp only [closedCutoffApprox_val V X hX] at hs
    exact tendsto_nhds_unique hs ((closedCutoffLimit_spec X.val t).2.2 x)
  simpa only [heq] using hτ

theorem tracialFunctional_gram_closedCutoff (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (Y : V.toStarSubalgebra) (t : ℝ) :
    τ ⟨closedCutoffLimit (Y * star Y).val t,
        closedCutoffLimit_mem V _ (Y * star Y).property t⟩ =
      τ ⟨closedCutoffLimit (star Y * Y).val t,
        closedCutoffLimit_mem V _ (star Y * Y).property t⟩ := by
  have hl := closedCutoffApprox_normal_functional_tendsto V τ hnormal
    (Y * star Y) (mul_star_self_nonneg Y) t
  have hr := closedCutoffApprox_normal_functional_tendsto V τ hnormal
    (star Y * Y) (star_mul_self_nonneg Y) t
  have he (j : ℕ) : τ (closedCutoffApprox (Y * star Y) t j) =
      τ (closedCutoffApprox (star Y * Y) t j) :=
    tracialFunctional_gram_cfc τ hpos hτ Y (closedCutoffScalar j t)
      (closedCutoffScalar_continuous j t)
  simp_rw [he] at hl
  exact tendsto_nhds_unique hl hr

omit [PartialOrder B] [StarOrderedRing B] in
theorem selfAdjoint_cfc_complex_decompose (X : B) (hX : IsSelfAdjoint X)
    (f : ℂ → ℂ) (hf : Continuous f) :
    cfc f X = cfc (fun x : ℝ => (f x).re) X + Complex.I • cfc (fun x : ℝ => (f x).im) X := by
  have he : f = fun z => ((f z).re : ℂ) + Complex.I * (f z).im := by
    funext z
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (f z)).symm
  calc
    cfc f X = cfc (fun z => ((f z).re : ℂ) + Complex.I * (f z).im) X :=
      congrArg (fun g : ℂ → ℂ => cfc g X) he
    _ = cfc (fun z : ℂ => ((f z).re : ℂ)) X +
        Complex.I • cfc (fun z : ℂ => ((f z).im : ℂ)) X := by
      rw [cfc_add X (fun z : ℂ => ((f z).re : ℂ))
        (fun z : ℂ => Complex.I * (f z).im) (by fun_prop) (by fun_prop),
        cfc_const_mul Complex.I (fun z : ℂ => ((f z).im : ℂ)) X (by fun_prop)]
    _ = _ := by
      rw [cfc_complex_eq_real X (fun z _ => by simp) hX,
        cfc_complex_eq_real X (fun z _ => by simp) hX]
      rfl

theorem tracialFunctional_gram_cfc_complex (τ : B →ₗ[ℂ] ℂ)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Y : B) (f : ℂ → ℂ) (hf : Continuous f) :
    τ (cfc f (Y * star Y)) = τ (cfc f (star Y * Y)) := by
  rw [selfAdjoint_cfc_complex_decompose _ (.of_nonneg (mul_star_self_nonneg Y)) f hf,
    selfAdjoint_cfc_complex_decompose _ (.of_nonneg (star_mul_self_nonneg Y)) f hf]
  simp only [map_add, map_smul]
  rw [tracialFunctional_gram_cfc τ hpos hτ Y (fun x : ℝ => (f x).re) (by fun_prop),
    tracialFunctional_gram_cfc τ hpos hτ Y (fun x : ℝ => (f x).im) (by fun_prop)]

end FreeComplements
