import CStarAbsorption.CyclicMarginalSupport

/-! # Finite cyclic cocycle coefficients and the real weight -/
namespace CStarAbsorption

noncomputable def cyclicCoefficientRestriction {G : Type*} [Group G]
    (w : G) (hw : orderOf w = 0) (x : G →₀ ℝ) : ℤ →₀ ℝ :=
  Finsupp.comapDomain (fun n : ℤ => w^n) x
    ((injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp hw)).injOn)

theorem cyclicCoefficientRestriction_apply {G : Type*} [Group G]
    (w : G) (hw : orderOf w = 0) (x : G →₀ ℝ) (n : ℤ) :
    cyclicCoefficientRestriction w hw x n = x (w^n) :=
  Finsupp.comapDomain_apply _ _ _ _

noncomputable def cyclicCoefficientPolynomial (γ : ℤ →₀ ℝ) : torusCharacterAlgebra :=
  ∑ n ∈ γ.support, (γ n : ℂ) • bundledTorusCharacter (n, -n)

theorem cyclicCoefficientPolynomial_swap (γ : ℤ →₀ ℝ)
    (z : UnitAddCircle × UnitAddCircle) :
    (cyclicCoefficientPolynomial γ).val z.swap = star ((cyclicCoefficientPolynomial γ).val z) := by
  classical
  simp [cyclicCoefficientPolynomial, bundledTorusCharacter, torusCharacter_apply,
    mul_comm]

noncomputable def cyclicRealWeight (γ : ℤ →₀ ℝ) : torusCharacterAlgebra :=
  (1 / 2 : ℂ) • (cyclicCoefficientPolynomial γ + star (cyclicCoefficientPolynomial γ))

theorem cyclicRealWeight_real (γ : ℤ →₀ ℝ) (z : UnitAddCircle × UnitAddCircle) :
    ((cyclicRealWeight γ).val z).im = 0 := by
  change ((1 / 2 : ℂ) * ((cyclicCoefficientPolynomial γ).val z +
    star ((cyclicCoefficientPolynomial γ).val z))).im = 0
  simp

theorem cyclicRealWeight_symmetric (γ : ℤ →₀ ℝ) (z : UnitAddCircle × UnitAddCircle) :
    (cyclicRealWeight γ).val z.swap = (cyclicRealWeight γ).val z := by
  change (1 / 2 : ℂ) * ((cyclicCoefficientPolynomial γ).val z.swap +
    star ((cyclicCoefficientPolynomial γ).val z.swap)) =
    (1 / 2 : ℂ) * ((cyclicCoefficientPolynomial γ).val z +
      star ((cyclicCoefficientPolynomial γ).val z))
  rw [cyclicCoefficientPolynomial_swap, star_star, add_comm]

noncomputable def weightedCharacterKernel (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra) :
    torusCharacterAlgebra := q * cyclicRealWeight γ

theorem weightedCharacterKernel_real (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra)
    (hq : ∀ z, (q.val z).im = 0) (z : UnitAddCircle × UnitAddCircle) :
    ((weightedCharacterKernel γ q).val z).im = 0 := by
  change (q.val z * (cyclicRealWeight γ).val z).im = 0
  simp only [Complex.mul_im, hq z, cyclicRealWeight_real, mul_zero, zero_mul, add_zero]

theorem weightedCharacterKernel_antisymmetric (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra)
    (hq : ∀ z, q.val z.swap = -q.val z) (z : UnitAddCircle × UnitAddCircle) :
    (weightedCharacterKernel γ q).val z.swap = -(weightedCharacterKernel γ q).val z := by
  change q.val z.swap * (cyclicRealWeight γ).val z.swap =
    -(q.val z * (cyclicRealWeight γ).val z)
  rw [hq, cyclicRealWeight_symmetric, neg_mul]

noncomputable def weightedCharacterMarginal (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra) :
    C(UnitAddCircle, ℂ) := characterMarginal (weightedCharacterKernel γ q).val

theorem weightedCharacterMarginal_polynomial (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra) :
    weightedCharacterMarginal γ q ∈ fourierSubalgebra (T := 1) :=
  characterMarginal_mem (weightedCharacterKernel γ q).property

theorem weightedCharacterMarginal_real (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra)
    (hq : ∀ z, (q.val z).im = 0) (z : UnitAddCircle) :
    (weightedCharacterMarginal γ q z).im = 0 :=
  characterMarginal_real _ (weightedCharacterKernel_real γ q hq) z

set_option maxHeartbeats 800000 in
theorem weightedCharacterMarginal_core_selfadjoint {G : Type*} [Group G]
    (w : G) (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0) :
    star (polynomialKernelMarginal w (weightedCharacterKernel γ q)) =
      polynomialKernelMarginal w (weightedCharacterKernel γ q) := by
  apply Subtype.val_injective
  exact groupCircleCalculus_marginal_selfadjoint w (weightedCharacterKernel γ q).val
    (weightedCharacterKernel_real γ q hq)

theorem cyclicRealWeight_eq_re (γ : ℤ →₀ ℝ) (z : UnitAddCircle × UnitAddCircle) :
    (cyclicRealWeight γ).val z = (((cyclicCoefficientPolynomial γ).val z).re : ℂ) := by
  change (1 / 2 : ℂ) * ((cyclicCoefficientPolynomial γ).val z +
    star ((cyclicCoefficientPolynomial γ).val z)) = _
  apply Complex.ext <;> simp
  ring

theorem weightedCharacterMarginal_apply (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra)
    (z : UnitAddCircle) :
    weightedCharacterMarginal γ q z =
      2 * (∫ y : UnitAddCircle, q.val (z,y) *
        (((cyclicCoefficientPolynomial γ).val (z,y)).re : ℂ)) := by
  change 2 * (∫ y : UnitAddCircle, q.val (z,y) * (cyclicRealWeight γ).val (z,y)) = _
  simp_rw [cyclicRealWeight_eq_re]

end CStarAbsorption
