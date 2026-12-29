import Microstates.BlockAssembly

namespace Microstates.BlockTrace
open Multiplicative CharacterBlocks BlockAssembly
open scoped Classical
noncomputable section
variable {D A M : Type*} [AddCommGroup D] [Fintype D] [CStarAlgebra A] [CStarAlgebra M]
  (u : Multiplicative D →* unitary M) (θ : A →⋆ₐ[ℂ] M)
  (τ : A →ₗ[ℂ] ℂ) (σ : M →ₗ[ℂ] ℂ)
  (ht : ∀ d : D, ∀ X, σ ((u (ofAdd d)).val * θ X) = if d = 0 then τ X else 0)
local notation "C" => AddChar D ℂ
include ht

theorem weight (χ : C) (X : A) :
    σ (block u χ * θ X) = (Fintype.card D : ℂ)⁻¹ * τ X := by
  rw [block,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,Finset.sum_eq_single 0]
  · rw [smul_mul_assoc,map_smul,ht,if_pos rfl,neg_zero,AddChar.map_zero_eq_one,one_smul]
    rfl
  · intro d _ hd
    rw [smul_mul_assoc,map_smul,ht,if_neg hd,smul_zero]
  · simp

theorem average (X : C → A) :
    σ (glue u θ X) = (Fintype.card D : ℂ)⁻¹ * ∑ χ, τ (X χ) := by
  rw [glue,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ => weight u θ τ σ ht χ (X χ)

theorem injective (faith : ∀ X, τ (star X * X) = 0 → X = 0)
    (hc : ∀ d X, (u (ofAdd d)).val * θ X = θ X * (u (ofAdd d)).val) :
    Function.Injective (assemble u θ hc) := by
  intro X Y h
  have hz : glue u θ (X-Y) = 0 :=
    (map_sub (assemble u θ hc) X Y).trans (sub_eq_zero.mpr h)
  apply sub_eq_zero.mp
  funext χ
  have he := separate u θ (X-Y) χ
  rw [hz,mul_zero] at he
  apply faith
  have hw := weight u θ τ σ ht χ (star ((X-Y) χ) * (X-Y) χ)
  rw [map_mul θ,← mul_assoc,central u θ hc,mul_assoc,← he,mul_zero,map_zero] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_left
    (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

end
end Microstates.BlockTrace
