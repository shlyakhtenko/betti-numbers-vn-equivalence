import Microstates.CharacterBlocks

/-! Assemble the character components in an algebra with a commuting copy. -/
namespace Microstates.BlockAssembly
open Multiplicative CharacterBlocks
noncomputable section
variable {D A M : Type*} [AddCommGroup D] [Fintype D] [CStarAlgebra A] [CStarAlgebra M]
  (u : Multiplicative D →* unitary M) (θ : A →⋆ₐ[ℂ] M)
  (hc : ∀ d X, (u (ofAdd d)).val * θ X = θ X * (u (ofAdd d)).val)
local notation "C" => AddChar D ℂ

def glue (X : C → A) := ∑ χ, block u χ * θ (X χ)

theorem separate (X : C → A) (χ : C) :
    block u χ * glue u θ X = block u χ * θ (X χ) := by
  unfold glue
  rw [Finset.mul_sum,Finset.sum_eq_single χ]
  · rw [← mul_assoc,idem]
  · intro ψ _ h
    rw [← mul_assoc,orthogonal _ _ _ (Ne.symm h),zero_mul]
  · simp

theorem elementary (d : D) (x : A) :
    glue u θ (fun χ => χ d • x) = (u (ofAdd d)).val * θ x := by
  rw [expand u d,Finset.sum_mul]
  unfold glue
  apply Finset.sum_congr rfl
  intro χ _
  rw [map_smul,mul_smul_comm,smul_mul_assoc]

include hc in
theorem central (χ : C) (x : A) : block u χ * θ x = θ x * block u χ := by
  rw [block,smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
  simp only [smul_mul_assoc,mul_smul_comm,hc]

def assemble (h : ∀ d X, (u (ofAdd d)).val * θ X = θ X * (u (ofAdd d)).val) :
    (C → A) →⋆ₐ[ℂ] M where
  toFun := glue u θ
  map_zero' := by simp [glue]
  map_one' := by simp [glue,total]
  map_add' := by intro X Y; simp [glue,mul_add,Finset.sum_add_distrib]
  map_mul' := by
    intro X Y
    change _ = (∑ χ, block u χ * θ (X χ)) * glue u θ Y
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Pi.mul_apply,map_mul,← mul_assoc,central u θ h χ (X χ),mul_assoc,mul_assoc,separate]
  commutes' z := by
    change glue u θ (fun _ => algebraMap ℂ A z) = _
    simp only [glue,← Finset.sum_mul,total,one_mul]
    exact θ.commutes z
  map_star' := by
    intro X
    simp only [glue,Pi.star_apply,map_star,star_sum,star_mul,adj,central u θ h]

theorem onto (h : ∀ d X, (u (ofAdd d)).val * θ X = θ X * (u (ofAdd d)).val)
    (span : ∀ Y : M, ∃ X : D → A, ∑ d, (u (ofAdd d)).val * θ (X d) = Y) :
    Function.Surjective (assemble u θ h) := by
  intro Y
  obtain ⟨X,rfl⟩ := span Y
  refine ⟨∑ d : D, (fun χ : C => χ d • X d),?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => elementary u θ d (X d)

end
end Microstates.BlockAssembly
