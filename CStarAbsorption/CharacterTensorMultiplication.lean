import CStarAbsorption.CharacterTensorEvaluation

/-! # Multiplicativity of character tensor evaluation -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

noncomputable def bundledTorusCharacter (n : ℤ × ℤ) : torusCharacterAlgebra :=
  ⟨torusCharacter n, Algebra.subset_adjoin ⟨n, rfl⟩⟩

theorem torusCharacterAlgebra_induction (P : torusCharacterAlgebra → Prop)
    (hchar : ∀ n, P (bundledTorusCharacter n)) (hzero : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (a : ℂ) p, P p → P (a • p)) (p : torusCharacterAlgebra) : P p := by
  obtain ⟨p, hp⟩ := p
  have hm : p ∈ Submodule.span ℂ (Set.range torusCharacter) := by
    rw [← torusCharacterAlgebra_span]; exact hp
  suffices h : ∃ h : p ∈ torusCharacterAlgebra, P ⟨p, h⟩ by
    obtain ⟨h, hh⟩ := h
    exact hh
  clear hp
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨_, hchar n⟩
  | zero => exact ⟨_, hzero⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨hx, ihx⟩ := ihx
    obtain ⟨hy, ihy⟩ := ihy
    exact ⟨_, hadd ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy⟩
  | smul a x hx ih =>
    obtain ⟨hx, ih⟩ := ih
    exact ⟨_, hsmul a ⟨x, hx⟩ ih⟩

theorem characterTensorEvaluation_character_mul {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (m n : ℤ × ℤ) :
    characterTensorEvaluation g (bundledTorusCharacter m * bundledTorusCharacter n) =
      characterTensorEvaluation g (bundledTorusCharacter m) *
        characterTensorEvaluation g (bundledTorusCharacter n) := by
  have h : bundledTorusCharacter m * bundledTorusCharacter n =
      bundledTorusCharacter (m + n) := Subtype.ext (torusCharacter_add m n).symm
  rw [h]
  simp only [bundledTorusCharacter, characterTensorEvaluation_character g hg,
    Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
  have hr (a b : G) : regularElement a * regularElement b = regularElement (a * b) :=
    ((regularElementMonoidHom G).map_mul a b).symm
  simp only [hr, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [(Commute.zpow_zpow_self g n.2 m.2).eq]

theorem characterTensorEvaluation_mul {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (p q : torusCharacterAlgebra) :
    characterTensorEvaluation g (p * q) =
      characterTensorEvaluation g p * characterTensorEvaluation g q := by
  let E := characterTensorLinearMap g hg
  change E (p * q) = E p * E q
  have hchar (m : ℤ × ℤ) (q : torusCharacterAlgebra) :
      E (bundledTorusCharacter m * q) = E (bundledTorusCharacter m) * E q := by
    induction q using torusCharacterAlgebra_induction with
    | hchar n => exact characterTensorEvaluation_character_mul g hg m n
    | hzero => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul a b hb => simp only [mul_smul_comm, map_smul, hb]
  induction p using torusCharacterAlgebra_induction with
  | hchar m => exact hchar m q
  | hzero => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul a b hb => simp only [smul_mul_assoc, map_smul, hb]

theorem characterTensorEvaluation_one {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) : characterTensorEvaluation g 1 = 1 := by
  have h : bundledTorusCharacter 0 = 1 := Subtype.ext torusCharacter_zero
  rw [← h]
  change characterTensorEvaluation g
    ⟨torusCharacter 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩ = 1
  rw [characterTensorEvaluation_character g hg]
  have hr : regularElement (1 : G) = 1 := (regularElementMonoidHom G).map_one
  simp [hr, Algebra.TensorProduct.one_def]

noncomputable def characterTensorAlgHom {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) :
    torusCharacterAlgebra →ₐ[ℂ] CoarseTensor (reducedGroupAlgebra G) :=
  AlgHom.ofLinearMap (characterTensorLinearMap g hg)
    (characterTensorEvaluation_one g hg) (characterTensorEvaluation_mul g hg)

theorem characterTensorEvaluation_star {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (p : torusCharacterAlgebra) :
    characterTensorEvaluation g (star p) = star (characterTensorEvaluation g p) := by
  let E := characterTensorLinearMap g hg
  change E (star p) = star (E p)
  induction p using torusCharacterAlgebra_induction with
  | hchar n =>
    have h : star (bundledTorusCharacter n) = bundledTorusCharacter (-n) :=
      Subtype.ext (torusCharacter_neg n).symm
    rw [h]
    change characterTensorEvaluation g (bundledTorusCharacter (-n)) =
      star (characterTensorEvaluation g (bundledTorusCharacter n))
    simp [bundledTorusCharacter, characterTensorEvaluation_character g hg,
      TensorProduct.star_tmul, ← op_star, regularElement_star]
  | hzero => simp
  | hadd a b ha hb => simp only [star_add, map_add, ha, hb]
  | hsmul a b hb => simp only [star_smul, map_smul, hb]

noncomputable def characterTensorStarAlgHom {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) :
    torusCharacterAlgebra →⋆ₐ[ℂ] CoarseTensor (reducedGroupAlgebra G) where
  toAlgHom := characterTensorAlgHom g hg
  map_star' := characterTensorEvaluation_star g hg

end CStarAbsorption
