import CStarAbsorption.CharacterTensorPullback

/-! # Reality and flip-adjoint symmetry of represented character kernels -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

noncomputable def characterKernelDagger (q : torusCharacterAlgebra) : torusCharacterAlgebra :=
  ⟨star (torusSwap q.val), torusCharacterAlgebra.star_mem' (torusSwap_mem q.property)⟩

theorem characterKernelDagger_character (n : ℤ × ℤ) :
    characterKernelDagger (bundledTorusCharacter n) = bundledTorusCharacter (-n.swap) := by
  apply Subtype.ext
  exact (congrArg star (torusSwap_character n)).trans (torusCharacter_neg n.swap).symm

theorem characterKernelDagger_add (p q : torusCharacterAlgebra) :
    characterKernelDagger (p + q) = characterKernelDagger p + characterKernelDagger q := by
  apply Subtype.ext
  ext z
  simp [characterKernelDagger, torusSwap]

theorem characterKernelDagger_smul (a : ℂ) (q : torusCharacterAlgebra) :
    characterKernelDagger (a • q) = star a • characterKernelDagger q := by
  apply Subtype.ext
  ext z
  simp [characterKernelDagger, torusSwap]

theorem characterKernelDagger_zero : characterKernelDagger 0 = 0 := by
  apply Subtype.ext
  ext z
  simp [characterKernelDagger, torusSwap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem characterTensorEvaluation_dagger {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra) :
    characterTensorEvaluation g (characterKernelDagger q) =
      coarseDagger (reducedGroupAlgebra G) (characterTensorEvaluation g q) := by
  let E := characterTensorLinearMap g hg
  change E (characterKernelDagger q) = coarseDagger _ (E q)
  induction q using torusCharacterAlgebra_induction with
  | hchar n =>
    rw [characterKernelDagger_character]
    change characterTensorEvaluation g (bundledTorusCharacter (-n.swap)) =
      coarseDagger _ (characterTensorEvaluation g (bundledTorusCharacter n))
    simp [bundledTorusCharacter, characterTensorEvaluation_character g hg,
      coarseDagger_tmul, regularElement_star]
  | hzero => simp [characterKernelDagger_zero]
  | hadd p q hp hq => simp only [characterKernelDagger_add, map_add, hp, hq]
  | hsmul a q hq =>
    simp only [characterKernelDagger_smul, map_smul, map_smulₛₗ, hq]
    rfl

theorem characterKernel_star_of_real (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) : star q = q := by
  apply Subtype.ext
  ext z
  apply Complex.ext
  · simp
  · simp [hr z]

theorem characterKernelDagger_of_real_antisymmetric (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    characterKernelDagger q = -q := by
  have hs := characterKernel_star_of_real q hr
  apply Subtype.ext
  ext z
  change star (q.val z.swap) = -q.val z
  rw [ha, star_neg]
  have hz := congrArg (fun p : torusCharacterAlgebra => p.val z) hs
  exact congrArg Neg.neg hz

theorem characterTensorEvaluation_skew_dagger {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) (ha : ∀ z, q.val z.swap = -q.val z) :
    coarseDagger (reducedGroupAlgebra G) (characterTensorEvaluation g q) =
      -characterTensorEvaluation g q := by
  rw [← characterTensorEvaluation_dagger g hg, characterKernelDagger_of_real_antisymmetric q hr ha]
  exact map_neg (characterTensorLinearMap g hg) q

theorem characterTensorEvaluation_selfadjoint {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (hr : ∀ z, (q.val z).im = 0) :
    star (characterTensorEvaluation g q) = characterTensorEvaluation g q := by
  rw [← characterTensorEvaluation_star g hg, characterKernel_star_of_real q hr]

theorem groupCircleCalculus_marginal_selfadjoint {G : Type*} [Group G]
    (g : G) (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hr : ∀ z, (q z).im = 0) :
    star (groupCircleCalculus g (characterMarginal q)) =
      groupCircleCalculus g (characterMarginal q) := by
  have hs : star (characterMarginal q) = characterMarginal q := by
    ext z
    apply Complex.ext
    · simp
    · simp [characterMarginal_real q hr z]
  rw [← map_star, hs]

end CStarAbsorption
