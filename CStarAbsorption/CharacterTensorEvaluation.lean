import CStarAbsorption.CharacterTensorBound
import CStarAbsorption.RowColumnDefinite

/-! # Coefficient-independent evaluation of character kernels as coarse tensors -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

noncomputable def characterSynthesis : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ]
    C(UnitAddCircle × UnitAddCircle, ℂ) := Finsupp.linearCombination ℂ torusCharacter

noncomputable def groupTensorSynthesis {G : Type*} [Group G] (g : G) :
    ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] CoarseTensor (reducedGroupAlgebra G) :=
  Finsupp.linearCombination ℂ (fun n => regularElement (g^n.1) ⊗ₜ[ℂ] op (regularElement (g^n.2)))

theorem groupTensorSynthesis_bound {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (c : (ℤ × ℤ) →₀ ℂ) :
    rowColumnSize G (groupTensorSynthesis g c) ≤ scalarRowColumnSize (characterSynthesis c) :=
  character_coefficient_tensor_bound g hg c.support c

theorem scalarRowColumnSize_zero : scalarRowColumnSize 0 = 0 := by
  have hr : scalarRowL2 0 = 0 := by ext x; simp [scalarRowL2]
  have hc : scalarColumnL2 0 = 0 := by ext x; simp [scalarColumnL2, scalarRowL2, torusSwap]
  simp [scalarRowColumnSize, hr, hc]

theorem groupTensorSynthesis_zero_of_character_zero {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (c : (ℤ × ℤ) →₀ ℂ)
    (hc : characterSynthesis c = 0) : groupTensorSynthesis g c = 0 := by
  have h := groupTensorSynthesis_bound g hg c
  rw [hc, scalarRowColumnSize_zero] at h
  exact (rowColumnSize_eq_zero_iff _).mp (le_antisymm h (rowColumnSize_nonneg G _))

theorem groupTensorSynthesis_eq_of_character_eq {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (c d : (ℤ × ℤ) →₀ ℂ)
    (h : characterSynthesis c = characterSynthesis d) :
    groupTensorSynthesis g c = groupTensorSynthesis g d := by
  have hz : characterSynthesis (c-d) = 0 := by rw [map_sub, h, sub_self]
  have he := groupTensorSynthesis_zero_of_character_zero g hg (c-d) hz
  rwa [map_sub, sub_eq_zero] at he

theorem characterSynthesis_surjective_on_algebra (p : torusCharacterAlgebra) :
    ∃ c : (ℤ × ℤ) →₀ ℂ, characterSynthesis c = p.val := by
  have hm : p.val ∈ torusCharacterAlgebra.toSubalgebra.toSubmodule := p.property
  rw [torusCharacterAlgebra_span] at hm
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hm

noncomputable def characterTensorEvaluation {G : Type*} [Group G] (g : G)
    (p : torusCharacterAlgebra) : CoarseTensor (reducedGroupAlgebra G) :=
  groupTensorSynthesis g (Classical.choose (characterSynthesis_surjective_on_algebra p))

theorem characterTensorEvaluation_eq {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (p : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ)
    (hc : characterSynthesis c = p.val) : characterTensorEvaluation g p = groupTensorSynthesis g c := by
  apply groupTensorSynthesis_eq_of_character_eq g hg
  exact (Classical.choose_spec (characterSynthesis_surjective_on_algebra p)).trans hc.symm

theorem characterTensorEvaluation_bound {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (p : torusCharacterAlgebra) :
    rowColumnSize G (characterTensorEvaluation g p) ≤ scalarRowColumnSize p.val := by
  have h := groupTensorSynthesis_bound g hg
    (Classical.choose (characterSynthesis_surjective_on_algebra p))
  rwa [Classical.choose_spec (characterSynthesis_surjective_on_algebra p)] at h

theorem characterTensorEvaluation_add {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (p q : torusCharacterAlgebra) :
    characterTensorEvaluation g (p + q) =
      characterTensorEvaluation g p + characterTensorEvaluation g q := by
  obtain ⟨c, hc⟩ := characterSynthesis_surjective_on_algebra p
  obtain ⟨d, hd⟩ := characterSynthesis_surjective_on_algebra q
  have hcd : characterSynthesis (c + d) = (p + q).val := by
    rw [map_add, hc, hd]; rfl
  rw [characterTensorEvaluation_eq g hg (p + q) (c + d) hcd,
    characterTensorEvaluation_eq g hg p c hc,
    characterTensorEvaluation_eq g hg q d hd, map_add]

theorem characterTensorEvaluation_smul {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (a : ℂ) (p : torusCharacterAlgebra) :
    characterTensorEvaluation g (a • p) = a • characterTensorEvaluation g p := by
  obtain ⟨c, hc⟩ := characterSynthesis_surjective_on_algebra p
  have hac : characterSynthesis (a • c) = (a • p).val := by
    rw [map_smul, hc]; rfl
  rw [characterTensorEvaluation_eq g hg (a • p) (a • c) hac,
    characterTensorEvaluation_eq g hg p c hc, map_smul]

noncomputable def characterTensorLinearMap {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) :
    torusCharacterAlgebra →ₗ[ℂ] CoarseTensor (reducedGroupAlgebra G) where
  toFun := characterTensorEvaluation g
  map_add' := characterTensorEvaluation_add g hg
  map_smul' := characterTensorEvaluation_smul g hg

theorem characterTensorEvaluation_character {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (n : ℤ × ℤ) :
    characterTensorEvaluation g
      ⟨torusCharacter n, Algebra.subset_adjoin ⟨n, rfl⟩⟩ =
      regularElement (g ^ n.1) ⊗ₜ[ℂ] op (regularElement (g ^ n.2)) := by
  have hc : characterSynthesis (Finsupp.single n 1) = torusCharacter n := by
    simp [characterSynthesis]
  rw [characterTensorEvaluation_eq g hg _ (Finsupp.single n 1) hc]
  simp [groupTensorSynthesis]

end CStarAbsorption
