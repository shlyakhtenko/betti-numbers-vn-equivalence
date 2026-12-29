import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.CStarAlgebra.Classes

/-! Minimal spectral projections for a represented finite abelian group. -/
namespace Microstates.CharacterBlocks
open Multiplicative
noncomputable section
variable {D A : Type*} [AddCommGroup D] [Fintype D] [CStarAlgebra A]
    (u : Multiplicative D →* unitary A)

def block (χ : AddChar D ℂ) : A :=
  (Fintype.card D : ℂ)⁻¹ • ∑ d : D, χ (-d) • (u (ofAdd d)).val

theorem adj (χ : AddChar D ℂ) : star (block u χ) = block u χ := by
  rw [block,star_smul,star_sum,star_inv₀,star_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg D) _ _ ?_
  intro d
  rw [star_smul,Complex.star_def,← AddChar.map_neg_eq_conj]
  change _ = χ (- -d) • (u (ofAdd (-d))).val
  rw [ofAdd_neg,map_inv]
  rfl

theorem eigen (χ : AddChar D ℂ) (d : D) :
    (u (ofAdd d)).val * block u χ = χ d • block u χ := by
  rw [block,mul_smul_comm,Finset.mul_sum,smul_comm (χ d)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft d) _ _ ?_
  intro a
  change _ = χ d • χ (-(d+a)) • (u (ofAdd (d+a))).val
  rw [mul_smul_comm,smul_smul,← AddChar.map_add_eq_mul,ofAdd_add,map_mul,
    show d + -(d+a) = -a by abel]
  rfl

theorem right (χ : AddChar D ℂ) (d : D) :
    block u χ * (u (ofAdd d)).val = χ d • block u χ := by
  have h := congrArg star (eigen u χ (-d))
  rw [star_mul,adj,star_smul,adj,Complex.star_def,← AddChar.map_neg_eq_conj,
    neg_neg,ofAdd_neg,map_inv] at h
  rw [show ((u (ofAdd d))⁻¹).val = star (u (ofAdd d)).val from rfl,star_star] at h
  exact h

theorem orthogonal (χ ψ : AddChar D ℂ) (h : χ ≠ ψ) : block u χ * block u ψ = 0 := by
  by_contra hn
  apply h
  ext d
  have e := mul_assoc (block u χ) (u (ofAdd d)).val (block u ψ)
  rw [right,eigen,smul_mul_assoc,mul_smul_comm] at e
  exact smul_left_injective ℂ hn e

theorem total : ∑ χ : AddChar D ℂ, block u χ = 1 := by
  classical
  unfold block
  rw [← Finset.smul_sum,Finset.sum_comm,Finset.sum_eq_single 0]
  · simp only [← Finset.sum_smul,AddChar.sum_apply_eq_ite,neg_zero,if_true,ofAdd_zero,
      map_one,Submonoid.coe_one,smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]
  · intro a _ ha
    rw [← Finset.sum_smul,AddChar.sum_apply_eq_ite,if_neg (neg_ne_zero.mpr ha),zero_smul]
  · simp

theorem idem (χ : AddChar D ℂ) : block u χ * block u χ = block u χ := by
  have h := congrArg (fun x => block u χ * x) (total u)
  change block u χ * (∑ ψ,block u ψ) = block u χ * 1 at h
  rw [Finset.mul_sum,Finset.sum_eq_single χ,mul_one] at h
  · exact h
  · exact fun ψ _ h => orthogonal u χ ψ (Ne.symm h)
  · simp

theorem expand (d : D) : (u (ofAdd d)).val = ∑ χ : AddChar D ℂ, χ d • block u χ := by
  simp_rw [← eigen]
  rw [← Finset.mul_sum,total,mul_one]

theorem weight (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1)
    (hu : ∀ d : D, d ≠ 0 → τ (u (ofAdd d)).val = 0) (χ : AddChar D ℂ) :
    τ (block u χ) = (Fintype.card D : ℂ)⁻¹ := by
  rw [block,map_smul,map_sum,Finset.sum_eq_single 0]
  · simp [hτ]
  · intro a _ ha
    rw [map_smul,hu a ha,smul_zero]
  · simp

end
end Microstates.CharacterBlocks
