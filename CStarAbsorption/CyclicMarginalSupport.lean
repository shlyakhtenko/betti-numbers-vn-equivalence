import CStarAbsorption.AmbientTraceSupport

/-! # Cyclic marginal support and extension of the integration identity -/
namespace CStarAbsorption

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem canonicalTrace_cyclic_product_zero {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (n : ℤ) (hg : g ∉ Subgroup.zpowers w) :
    canonicalTrace G (regularElement (w^n) * regularElement g) = 0 := by
  have hn : w^n*g ≠ 1 := by
    intro h
    apply hg
    exact Subgroup.mem_zpowers_iff.mpr ⟨-n,
      (zpow_neg w n).trans (eq_inv_of_mul_eq_one_right h).symm⟩
  exact (congrArg (canonicalTrace G) ((regularElementMonoidHom G).map_mul (w^n) g).symm).trans
    ((canonicalTrace_regularElement (w^n*g)).trans (if_neg hn))

noncomputable def cyclicTracePairing {G : Type*} [Group G] (w g : G) :
    C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ :=
  (canonicalTrace G).toLinearMap.comp
    ((LinearMap.mulRight ℂ (regularElement g)).comp (groupCircleCalculus w).toLinearMap)

theorem cyclicTracePairing_character {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (n : ℤ) (hg : g ∉ Subgroup.zpowers w) :
    cyclicTracePairing w g (fourier n) = 0 :=
  (congrArg (fun a => canonicalTrace G (a * regularElement g))
    (groupCircleCalculus_character w n)).trans (canonicalTrace_cyclic_product_zero w g n hg)

theorem cyclicTracePairing_polynomial_zero {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (hg : g ∉ Subgroup.zpowers w) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) : cyclicTracePairing w g f = 0 := by
  have hm : f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
  rw [fourierSubalgebra_coe] at hm
  clear hf
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    exact cyclicTracePairing_character w g n hg
  | zero => exact map_zero (cyclicTracePairing w g)
  | add f k hf hk ihf ihk => simp only [map_add, ihf, ihk, add_zero]
  | smul a f hf ih => simp only [map_smul, ih, smul_zero]

theorem polynomialCoreTrace_cyclic_marginal_zero {G : Type*} [Group G] [DecidableEq G]
    (w g : G) (hg : g ∉ Subgroup.zpowers w) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) (ξ : reducedPolynomialCore G)
    (hξ : ξ.val = groupCircleCalculus w f) :
    polynomialCoreTrace G (ξ * polynomialRegular g) = 0 := by
  change canonicalTrace G (ξ.val * regularElement g) = 0
  exact (congrArg (fun a => canonicalTrace G (a * regularElement g)) hξ).trans
    (cyclicTracePairing_polynomial_zero w g hg f hf)

theorem polynomialCore_integration_of_cyclic {G : Type*} [Group G] [DecidableEq G]
    (w : G) (D : CoarseDerivation (reducedPolynomialCore G))
    (ξ : reducedPolynomialCore G) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) (hξ : ξ.val = groupCircleCalculus w f)
    (hoff : ∀ g, g ∉ Subgroup.zpowers w →
      coarseTrace _ (polynomialCoreTrace G) (D.toLinearMap (polynomialRegular g)) = 0)
    (hcyc : ∀ n : ℤ, polynomialCoreTrace G (ξ * polynomialRegular (w^n)) =
      coarseTrace _ (polynomialCoreTrace G) (D.toLinearMap (polynomialRegular (w^n))))
    (a : reducedPolynomialCore G) :
    polynomialCoreTrace G (ξ*a) = coarseTrace _ (polynomialCoreTrace G) (D.toLinearMap a) := by
  let L := (polynomialCoreTrace G).comp (LinearMap.mulLeft ℂ ξ)
  let R := (coarseTrace _ (polynomialCoreTrace G)).comp D.toLinearMap
  have he : L = R := by
    apply polynomialCore_linearMap_ext (G := G) (M := ℂ)
    intro g
    by_cases hg : g ∈ Subgroup.zpowers w
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact hcyc n
    · exact (polynomialCoreTrace_cyclic_marginal_zero w g hg f hf ξ hξ).trans (hoff g hg).symm
  exact congrArg (fun F : reducedPolynomialCore G →ₗ[ℂ] ℂ => F a) he

theorem finiteCocycle_conjugate_of_cyclic {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (q : torusCharacterAlgebra) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
      characterTensorEvaluation w q)
    (ξ : reducedPolynomialCore (FreeGroup ι)) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) (hξ : ξ.val = groupCircleCalculus w f)
    (hself : star ξ = ξ)
    (hcyc : ∀ n : ℤ, polynomialCoreTrace (FreeGroup ι) (ξ * polynomialRegular (w^n)) =
      coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
        ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
          (polynomialRegular (w^n)))) :
    IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
      (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K) ξ := by
  refine ⟨hself, ?_⟩
  exact polynomialCore_integration_of_cyclic w
    (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K) ξ f hf hξ
    (fun g hg => finiteCocycle_lifted_kernel_trace_off_cyclic v w g hw hg q K hK) hcyc

end CStarAbsorption
