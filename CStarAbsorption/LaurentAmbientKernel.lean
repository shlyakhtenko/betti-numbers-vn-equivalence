import CStarAbsorption.DerivationReality
import CStarAbsorption.CoarseTensorTransport

/-! # The Laurent kernel used in the ambient cocycle derivation -/
namespace CStarAbsorption

theorem characterKernelDagger_mul (p q : torusCharacterAlgebra) :
    characterKernelDagger (p*q) = characterKernelDagger p * characterKernelDagger q := by
  apply Subtype.ext
  ext z
  simp [characterKernelDagger, torusSwap]

theorem characterKernelDagger_sub (p q : torusCharacterAlgebra) :
    characterKernelDagger (p-q) = characterKernelDagger p - characterKernelDagger q := by
  apply Subtype.ext
  ext z
  simp [characterKernelDagger, torusSwap]

theorem characterKernelDagger_one : characterKernelDagger 1 = 1 := by
  apply Subtype.ext
  ext z
  simp [characterKernelDagger, torusSwap]

noncomputable def ambientLaurentKernel (q : torusCharacterAlgebra) : torusCharacterAlgebra :=
  (bundledTorusCharacter (1, -1) - 1) * q

theorem ambientLaurentKernel_dagger (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    characterKernelDagger (ambientLaurentKernel q) = -ambientLaurentKernel q := by
  have hc : characterKernelDagger (bundledTorusCharacter (1, -1)) =
      bundledTorusCharacter (1, -1) := by
    simpa using characterKernelDagger_character (1, -1)
  rw [ambientLaurentKernel, characterKernelDagger_mul, characterKernelDagger_sub,
    hc, characterKernelDagger_one, characterKernelDagger_of_real_antisymmetric q hr ha]
  apply Subtype.ext
  ext z
  change (torusCharacter (1, -1) z - 1) * (-q.val z) =
    -((torusCharacter (1, -1) z - 1) * q.val z)
  exact mul_neg _ _

theorem ambientLaurentKernel_apply (q : torusCharacterAlgebra)
    (z : UnitAddCircle × UnitAddCircle) :
    (ambientLaurentKernel q).val z =
      (fourier (1 : ℤ) z.1 - fourier (1 : ℤ) z.2) * q.val z * fourier (-1 : ℤ) z.2 := by
  have hm : fourier (1 : ℤ) z.2 * fourier (-1 : ℤ) z.2 = 1 := by
    rw [← fourier_add]
    simp
  change (fourier (1 : ℤ) z.1 * fourier (-1 : ℤ) z.2 - 1) * q.val z = _
  calc
    _ = (fourier (1 : ℤ) z.1 * fourier (-1 : ℤ) z.2 -
        fourier (1 : ℤ) z.2 * fourier (-1 : ℤ) z.2) * q.val z := by rw [hm]
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem ambientLaurentKernel_evaluation_skew {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    coarseDagger _ (characterTensorEvaluation g (ambientLaurentKernel q)) =
      -characterTensorEvaluation g (ambientLaurentKernel q) :=
  (characterTensorEvaluation_dagger g hg (ambientLaurentKernel q)).symm.trans
    ((congrArg (characterTensorEvaluation g) (ambientLaurentKernel_dagger q hr ha)).trans
      (map_neg (characterTensorLinearMap g hg) (ambientLaurentKernel q)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ambientLaurentKernel_core_lift {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ K : CoarseTensor (reducedPolynomialCore G),
      coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap K =
        characterTensorEvaluation g (ambientLaurentKernel q) ∧ coarseDagger _ K = -K := by
  let h := characterTensorEvaluation_polynomial_lift g hg (ambientLaurentKernel q)
  let K := Classical.choose h
  have hK := Classical.choose_spec h
  refine ⟨K, hK, ?_⟩
  apply coarseTensorMap_reflect_skew (reducedPolynomialCore G).subtype Subtype.val_injective
  exact (congrArg (coarseDagger _) hK).trans
    ((ambientLaurentKernel_evaluation_skew g hg q hr ha).trans (congrArg Neg.neg hK.symm))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_ambientLaurentKernel_real_derivation {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : w ≠ 1) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)),
      coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
        characterTensorEvaluation w (ambientLaurentKernel q) ∧
      coarseDagger _ K = -K ∧
      coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x K) := by
  classical
  let h := ambientLaurentKernel_core_lift w (freeGroup_nontrivial_infiniteOrder w hw) q hr ha
  let K := Classical.choose h
  have hK := Classical.choose_spec h
  exact ⟨K, hK.1, hK.2, finiteCoboundaryKernelDerivation_real i x K hK.2⟩

end CStarAbsorption
