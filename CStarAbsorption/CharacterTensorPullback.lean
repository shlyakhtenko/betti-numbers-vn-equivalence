import CStarAbsorption.CharacterTensorMultiplication

/-! # One-variable pullbacks and the concrete kernel derivation -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

theorem characterTensorPullback_fst {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) :
    ∃ hp : f.comp ⟨Prod.fst, continuous_fst⟩ ∈ torusCharacterAlgebra,
      characterTensorEvaluation g ⟨_, hp⟩ = groupCircleCalculus g f ⊗ₜ[ℂ] (1 : (reducedGroupAlgebra G)ᵐᵒᵖ) := by
  have hm : f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
  rw [fourierSubalgebra_coe] at hm
  clear hf
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    have he : (fourier n).comp ⟨Prod.fst, continuous_fst⟩ =
        torusCharacter (n, 0) := by ext z; simp [torusCharacter_apply]
    have hp : (fourier n).comp ⟨Prod.fst, continuous_fst⟩ ∈ torusCharacterAlgebra := by
      rw [he]; exact Algebra.subset_adjoin ⟨(n, 0), rfl⟩
    refine ⟨hp, ?_⟩
    have hh : (⟨_, hp⟩ : torusCharacterAlgebra) = bundledTorusCharacter (n, 0) :=
      Subtype.ext he
    rw [hh]
    have hr : regularElement (1 : G) = 1 := (regularElementMonoidHom G).map_one
    simp [bundledTorusCharacter, characterTensorEvaluation_character g hg,
      groupCircleCalculus_character, hr]
  | zero =>
    refine ⟨by simp, ?_⟩
    change characterTensorLinearMap g hg 0 = _
    simp
  | add f k hf hk ihf ihk =>
    obtain ⟨hf, ihf⟩ := ihf
    obtain ⟨hk, ihk⟩ := ihk
    refine ⟨torusCharacterAlgebra.add_mem hf hk, ?_⟩
    change characterTensorEvaluation g
      ((⟨_, hf⟩ : torusCharacterAlgebra) + ⟨_, hk⟩) = _
    rw [characterTensorEvaluation_add g hg, ihf, ihk]
    simp [TensorProduct.add_tmul]
  | smul a f hf ih =>
    obtain ⟨hf, ih⟩ := ih
    refine ⟨torusCharacterAlgebra.smul_mem hf a, ?_⟩
    change characterTensorEvaluation g (a • (⟨_, hf⟩ : torusCharacterAlgebra)) = _
    rw [characterTensorEvaluation_smul g hg, ih]
    simp [TensorProduct.smul_tmul']

theorem characterTensorPullback_snd {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) :
    ∃ hp : f.comp ⟨Prod.snd, continuous_snd⟩ ∈ torusCharacterAlgebra,
      characterTensorEvaluation g ⟨_, hp⟩ = (1 : reducedGroupAlgebra G) ⊗ₜ[ℂ] op (groupCircleCalculus g f) := by
  have hm : f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
  rw [fourierSubalgebra_coe] at hm
  clear hf
  induction hm using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    have he : (fourier n).comp ⟨Prod.snd, continuous_snd⟩ =
        torusCharacter (0, n) := by ext z; simp [torusCharacter_apply]
    have hp : (fourier n).comp ⟨Prod.snd, continuous_snd⟩ ∈ torusCharacterAlgebra := by
      rw [he]; exact Algebra.subset_adjoin ⟨(0, n), rfl⟩
    refine ⟨hp, ?_⟩
    have hh : (⟨_, hp⟩ : torusCharacterAlgebra) = bundledTorusCharacter (0, n) :=
      Subtype.ext he
    rw [hh]
    have hr : regularElement (1 : G) = 1 := (regularElementMonoidHom G).map_one
    simp [bundledTorusCharacter, characterTensorEvaluation_character g hg,
      groupCircleCalculus_character, hr]
  | zero =>
    refine ⟨by simp, ?_⟩
    change characterTensorLinearMap g hg 0 = _
    simp
  | add f k hf hk ihf ihk =>
    obtain ⟨hf, ihf⟩ := ihf
    obtain ⟨hk, ihk⟩ := ihk
    refine ⟨torusCharacterAlgebra.add_mem hf hk, ?_⟩
    change characterTensorEvaluation g
      ((⟨_, hf⟩ : torusCharacterAlgebra) + ⟨_, hk⟩) = _
    rw [characterTensorEvaluation_add g hg, ihf, ihk]
    simp [TensorProduct.tmul_add]
  | smul a f hf ih =>
    obtain ⟨hf, ih⟩ := ih
    refine ⟨torusCharacterAlgebra.smul_mem hf a, ?_⟩
    change characterTensorEvaluation g (a • (⟨_, hf⟩ : torusCharacterAlgebra)) = _
    rw [characterTensorEvaluation_smul g hg, ih]
    simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul]

set_option maxHeartbeats 800000 in
theorem characterTensorEvaluation_derivation {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (f : C(UnitAddCircle, ℂ)) (hf : f ∈ fourierSubalgebra (T := 1)) :
    ∃ hd : circleKernelDerivation q.val f ∈ torusCharacterAlgebra,
      characterTensorEvaluation g ⟨_, hd⟩ =
        coarseLeft (reducedGroupAlgebra G) (groupCircleCalculus g f)
          (characterTensorEvaluation g q) -
        coarseRight (reducedGroupAlgebra G) (characterTensorEvaluation g q)
          (groupCircleCalculus g f) := by
  obtain ⟨hl, el⟩ := characterTensorPullback_fst g hg f hf
  obtain ⟨hr, er⟩ := characterTensorPullback_snd g hg f hf
  refine ⟨torusCharacterAlgebra.mul_mem (torusCharacterAlgebra.sub_mem hl hr) q.property, ?_⟩
  let E := characterTensorAlgHom g hg
  change E (((⟨_, hl⟩ : torusCharacterAlgebra) - ⟨_, hr⟩) * q) = _
  rw [map_mul, map_sub E]
  change (characterTensorEvaluation g ⟨_, hl⟩ -
    characterTensorEvaluation g ⟨_, hr⟩) * characterTensorEvaluation g q = _
  rw [el, er, sub_mul]
  rfl

theorem characterTensor_derivation_residual_bound {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (q : torusCharacterAlgebra)
    (f : C(UnitAddCircle, ℂ)) (hf : f ∈ fourierSubalgebra (T := 1)) :
    rowColumnSize G
      (coarseLeft (reducedGroupAlgebra G) (groupCircleCalculus g f)
        (characterTensorEvaluation g q) -
       coarseRight (reducedGroupAlgebra G) (characterTensorEvaluation g q)
        (groupCircleCalculus g f) - 1) ≤
      scalarRowColumnSize (circleKernelDerivation q.val f - 1) := by
  obtain ⟨hd, he⟩ := characterTensorEvaluation_derivation g hg q f hf
  have h := characterTensorEvaluation_bound g hg ((⟨_, hd⟩ : torusCharacterAlgebra) - 1)
  have hsub : characterTensorEvaluation g ((⟨_, hd⟩ : torusCharacterAlgebra) - 1) =
      characterTensorEvaluation g ⟨_, hd⟩ - 1 := by
    change characterTensorLinearMap g hg (_ - 1) = _
    rw [map_sub (characterTensorLinearMap g hg)]
    rw [show characterTensorLinearMap g hg 1 = 1 from characterTensorEvaluation_one g hg]
    rfl
  rw [hsub, he] at h
  exact h

theorem exists_character_tensor_small_residual {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : torusCharacterAlgebra,
      (∀ z, (q.val z).im = 0) ∧ (∀ z, q.val z.swap = -q.val z) ∧
      rowColumnSize G
        (coarseLeft (reducedGroupAlgebra G) (groupCircleCalculus g (characterMarginal q.val))
          (characterTensorEvaluation g q) -
         coarseRight (reducedGroupAlgebra G) (characterTensorEvaluation g q)
          (groupCircleCalculus g (characterMarginal q.val)) - 1) < ε := by
  obtain ⟨q, hq, hr, ha, he⟩ := exists_character_kernel_small_rowColumn ε hε
  refine ⟨⟨q, hq⟩, hr, ha, ?_⟩
  exact (characterTensor_derivation_residual_bound g hg ⟨q, hq⟩
    (characterMarginal q) (characterMarginal_mem hq)).trans_lt he

end CStarAbsorption
