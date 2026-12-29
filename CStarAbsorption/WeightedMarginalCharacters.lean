import CStarAbsorption.PolynomialCharacterEvaluation

/-! # Character formulas for weighted cyclic marginals -/
namespace CStarAbsorption

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def bundledTorusSwap : torusCharacterAlgebra →ₗ[ℂ] torusCharacterAlgebra where
  toFun q := ⟨torusSwap q.val, torusSwap_mem q.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bundledTorusSwap_character (p : ℤ × ℤ) :
    bundledTorusSwap (bundledTorusCharacter p) = bundledTorusCharacter p.swap :=
  Subtype.ext (torusSwap_character p)

theorem bundledTorusSwap_antisymmetric (q : torusCharacterAlgebra)
    (hq : ∀ z, q.val z.swap = -q.val z) : bundledTorusSwap q = -q := by
  exact Subtype.ext (ContinuousMap.ext hq)

noncomputable def characterMarginalLinear :
    C(UnitAddCircle × UnitAddCircle, ℂ) →ₗ[ℂ] C(UnitAddCircle, ℂ) where
  toFun := characterMarginal
  map_add' := characterMarginal_add
  map_smul' := characterMarginal_smul

noncomputable def kernelMarginalLinear (F : torusCharacterAlgebra) :
    torusCharacterAlgebra →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
  characterMarginalLinear.comp
    (torusCharacterAlgebra.subtype.toLinearMap.comp (LinearMap.mulRight ℂ F))

theorem cyclicTracePairing_power_character {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (n j : ℤ) :
    cyclicTracePairing w (w^n) (fourier j) = if j+n = 0 then 1 else 0 := by
  change canonicalTrace G (groupCircleCalculus w (fourier j) * regularElement (w^n)) = _
  rw [groupCircleCalculus_character]
  have hm : regularElement (w^j) * regularElement (w^n) = regularElement (w^j*w^n) :=
    ((regularElementMonoidHom G).map_mul (w^j) (w^n)).symm
  rw [hm, ← zpow_add, canonicalTrace_regularElement]
  simp only [infiniteOrder_zpow_eq_one w hw]

theorem characterMarginal_diagonal_character (j k m : ℤ) :
    characterMarginal ((bundledTorusCharacter (j,k) *
      bundledTorusCharacter (m,-m)).val) =
      if k = m then (2 : ℂ) • fourier (j+k) else 0 := by
  have hm : (bundledTorusCharacter (j,k) * bundledTorusCharacter (m,-m)).val =
      torusCharacter (j+m,k-m) := (torusCharacter_add (j,k) (m,-m)).symm
  rw [hm, characterMarginal_character_explicit]
  by_cases h : k = m <;> simp [h, sub_eq_zero]

theorem kernelMarginalLinear_coefficient_character (γ : ℤ →₀ ℝ) (j k : ℤ) :
    kernelMarginalLinear (cyclicCoefficientPolynomial γ) (bundledTorusCharacter (j,k)) =
      (2 * (γ k : ℂ)) • fourier (j+k) := by
  change characterMarginalLinear (torusCharacterAlgebra.subtype.toLinearMap
    (bundledTorusCharacter (j,k) *
      (∑ m ∈ γ.support, (γ m : ℂ) • bundledTorusCharacter (m,-m)))) = _
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  change (∑ m ∈ γ.support, (γ m : ℂ) • characterMarginal
    ((bundledTorusCharacter (j,k) * bundledTorusCharacter (m,-m)).val)) = _
  simp_rw [characterMarginal_diagonal_character]
  change (∑ m ∈ γ.support, (γ m : ℂ) •
    (if k = m then (2 : ℂ) • (fourier (j+k) : C(UnitAddCircle, ℂ)) else 0)) = _
  ext z
  have hp (m : ℤ) :
      (if k = m then (2 : ℂ) • (fourier (j+k) : C(UnitAddCircle, ℂ)) else 0) z =
        if k = m then 2 * fourier (j+k) z else 0 := by
    split_ifs <;> rfl
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, hp,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq]
  by_cases hk : k ∈ γ.support
  · simp [hk]; ring
  · simp [hk, Finsupp.notMem_support_iff.mp hk]

theorem cyclicCoefficientPolynomial_star (γ : ℤ →₀ ℝ) :
    star (cyclicCoefficientPolynomial γ) =
      ∑ m ∈ γ.support, (γ m : ℂ) • bundledTorusCharacter (-m,m) := by
  have hc (m : ℤ) : star (bundledTorusCharacter (m,-m)) =
      bundledTorusCharacter (-m,m) :=
    (Subtype.ext (torusCharacter_neg (m,-m)).symm).trans
      (congrArg bundledTorusCharacter (by simp))
  simp only [cyclicCoefficientPolynomial, star_sum, star_smul, hc]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem kernelMarginalLinear_star_coefficient_character (γ : ℤ →₀ ℝ) (j k : ℤ) :
    kernelMarginalLinear (star (cyclicCoefficientPolynomial γ))
      (bundledTorusCharacter (j,k)) =
      (2 * (γ (-k) : ℂ)) • fourier (j+k) := by
  rw [cyclicCoefficientPolynomial_star]
  change characterMarginalLinear (torusCharacterAlgebra.subtype.toLinearMap
    (bundledTorusCharacter (j,k) *
      (∑ m ∈ γ.support, (γ m : ℂ) • bundledTorusCharacter (-m,m)))) = _
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  have hm (m : ℤ) : bundledTorusCharacter (-m,m) =
      bundledTorusCharacter (-m,-(-m)) := by simp
  simp_rw [hm]
  change (∑ m ∈ γ.support, (γ m : ℂ) • characterMarginal
    ((bundledTorusCharacter (j,k) * bundledTorusCharacter (-m,-(-m))).val)) = _
  simp_rw [characterMarginal_diagonal_character]
  ext z
  have hp (m : ℤ) :
      (if k = -m then (2 : ℂ) • (fourier (j+k) : C(UnitAddCircle, ℂ)) else 0) z =
        if -k = m then 2 * fourier (j+k) z else 0 := by
    by_cases h : k = -m
    · simp only [if_pos h, show -k = m by omega, if_true]
      rfl
    · simp only [if_neg h, show ¬ -k = m by omega, if_false]
      rfl
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, hp,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq]
  by_cases hk : -k ∈ γ.support
  · simp [hk]; ring
  · simp [hk, Finsupp.notMem_support_iff.mp hk]

theorem kernelMarginalLinear_real_weight (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra) :
    kernelMarginalLinear (cyclicRealWeight γ) q = (1/2 : ℂ) •
      (kernelMarginalLinear (cyclicCoefficientPolynomial γ) q +
        kernelMarginalLinear (star (cyclicCoefficientPolynomial γ)) q) := by
  change characterMarginalLinear (torusCharacterAlgebra.subtype.toLinearMap
    (q * ((1/2 : ℂ) • (cyclicCoefficientPolynomial γ +
      star (cyclicCoefficientPolynomial γ))))) = _
  simp only [mul_smul_comm, mul_add, map_smul, map_add]
  rfl

theorem weightedCharacterMarginal_character (γ : ℤ →₀ ℝ) (j k : ℤ) :
    weightedCharacterMarginal γ (bundledTorusCharacter (j,k)) =
      ((γ k : ℂ) + (γ (-k) : ℂ)) • fourier (j+k) := by
  change kernelMarginalLinear (cyclicRealWeight γ) (bundledTorusCharacter (j,k)) = _
  rw [kernelMarginalLinear_real_weight, kernelMarginalLinear_coefficient_character,
    kernelMarginalLinear_star_coefficient_character]
  ext z
  simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul]
  ring

noncomputable def kernelTracePairing {G : Type*} [Group G] (w : G) (n : ℤ)
    (F : torusCharacterAlgebra) : torusCharacterAlgebra →ₗ[ℂ] ℂ :=
  (cyclicTracePairing w (w^n)).comp (kernelMarginalLinear F)

theorem kernelTracePairing_coefficient_character {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (n : ℤ) (γ : ℤ →₀ ℝ) (j k : ℤ) :
    kernelTracePairing w n (cyclicCoefficientPolynomial γ) (bundledTorusCharacter (j,k)) =
      (2 * (γ k : ℂ)) * (if j+k+n = 0 then 1 else 0) := by
  change cyclicTracePairing w (w^n)
    (kernelMarginalLinear (cyclicCoefficientPolynomial γ) (bundledTorusCharacter (j,k))) = _
  rw [kernelMarginalLinear_coefficient_character, map_smul,
    cyclicTracePairing_power_character w hw]
  rfl

theorem kernelTracePairing_star_coefficient_character {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (n : ℤ) (γ : ℤ →₀ ℝ) (j k : ℤ) :
    kernelTracePairing w n (star (cyclicCoefficientPolynomial γ))
      (bundledTorusCharacter (j,k)) =
      (2 * (γ (-k) : ℂ)) * (if j+k+n = 0 then 1 else 0) := by
  change cyclicTracePairing w (w^n)
    (kernelMarginalLinear (star (cyclicCoefficientPolynomial γ))
      (bundledTorusCharacter (j,k))) = _
  rw [kernelMarginalLinear_star_coefficient_character, map_smul,
    cyclicTracePairing_power_character w hw]
  rfl

theorem kernelTracePairing_real_weight {G : Type*} [Group G] (w : G) (n : ℤ)
    (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra) :
    kernelTracePairing w n (cyclicRealWeight γ) q = (1/2 : ℂ) *
      (kernelTracePairing w n (cyclicCoefficientPolynomial γ) q +
        kernelTracePairing w n (star (cyclicCoefficientPolynomial γ)) q) := by
  change cyclicTracePairing w (w^n) (kernelMarginalLinear (cyclicRealWeight γ) q) = _
  rw [kernelMarginalLinear_real_weight, map_smul, map_add]
  rfl

theorem cyclicMultiplierTrace_pairing_difference {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n : ℤ)
    (q : torusCharacterAlgebra) :
    cyclicMultiplierTrace v w hw n q = (1/2 : ℂ) *
      (kernelTracePairing w n
        (cyclicCoefficientPolynomial (cyclicCoefficientRestriction w hw
          (finiteSupportFreeCocycle v w))) q -
        kernelTracePairing w n
          (star (cyclicCoefficientPolynomial (cyclicCoefficientRestriction w hw
            (finiteSupportFreeCocycle v w)))) (bundledTorusSwap q)) := by
  induction q using torusCharacterAlgebra_induction with
  | hchar p =>
    rcases p with ⟨j,k⟩
    simp only [cyclicMultiplierTrace_character, bundledTorusSwap_character,
      Prod.swap_prod_mk, kernelTracePairing_coefficient_character w hw,
      kernelTracePairing_star_coefficient_character w hw, cyclicCoefficientRestriction_apply]
    rw [add_comm j k]
    ring
  | hzero => simp only [map_zero, sub_self, mul_zero]
  | hadd p q hp hq => simp only [map_add, hp, hq]; ring
  | hsmul a q hq => simp only [map_smul, hq, smul_eq_mul]; ring

theorem cyclicMultiplierTrace_weighted_marginal {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n : ℤ)
    (q : torusCharacterAlgebra) (hq : ∀ z, q.val z.swap = -q.val z) :
    cyclicMultiplierTrace v w hw n q = cyclicTracePairing w (w^n)
      (weightedCharacterMarginal
        (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w)) q) := by
  have hn := map_neg (kernelTracePairing w n
    (star (cyclicCoefficientPolynomial
      (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w))))) q
  rw [cyclicMultiplierTrace_pairing_difference, bundledTorusSwap_antisymmetric q hq,
    hn, sub_neg_eq_add]
  exact (kernelTracePairing_real_weight w n
    (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w)) q).symm

theorem finiteCocycle_weighted_conjugate {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (q : torusCharacterAlgebra) (hr : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
      characterTensorEvaluation w (ambientLaurentKernel q)) :
    IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
      (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K)
      (polynomialKernelMarginal w (weightedCharacterKernel
        (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w)) q)) := by
  apply finiteCocycle_conjugate_of_cyclic v w hw (ambientLaurentKernel q) K hK _
    (weightedCharacterMarginal
      (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w)) q)
    (weightedCharacterMarginal_polynomial _ q) rfl
    (weightedCharacterMarginal_core_selfadjoint w _ q hr)
  intro n
  exact (cyclicMultiplierTrace_weighted_marginal v w hw n q ha).symm.trans
    (cyclicMultiplierTrace_eq_lift v w hw n q K hK)

end CStarAbsorption
