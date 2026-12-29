import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Weighted Bessel estimate in Lemma 2.5

Here `v h` models the compression `p h p`. The coverage includes vanishing overlaps.
The matrix index `I` can be instantiated by `F × F`. We put `v h` first in the inner
product in accordance with Mathlib's convention of linearity in the second variable.
-/

namespace Microstates.Energy

open scoped InnerProductSpace

variable {G I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (ψ : G → ℝ) (v : G → H)
variable (orth : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0)
variable (overlap : ∀ h, ‖v h‖ ^ 2 ≤ Real.exp (-ψ h))

include orth overlap in
/-- Exponential Bessel inequality, including summability, for a single entry. -/
theorem weighted_bessel (x : H) :
    Summable (fun h => Real.exp (ψ h) * ‖⟪v h, x⟫_ℂ‖ ^ 2) ∧
      ∑' h, Real.exp (ψ h) * ‖⟪v h, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let S : Set G := {h | v h ≠ 0}
  let u : S → H := fun h => ((‖v h‖⁻¹ : ℝ) : ℂ) • v h
  have unit : Orthonormal ℂ u := by
    constructor
    · intro h
      have hv := norm_ne_zero_iff.mpr (show v h ≠ 0 from h.property)
      simp [u, norm_smul, hv]
    · intro i j h
      have hij := orth (show i.val ≠ j.val from fun he => h (Subtype.ext he))
      simp [u, inner_smul_left, inner_smul_right, hij]
  let f := fun h => Real.exp (ψ h) * ‖⟪v h, x⟫_ℂ‖ ^ 2
  have supp : Function.support f ⊆ S := by
    intro i hi he
    exact hi (by simp [f, he])
  have bound (i : S) : f i ≤ ‖⟪u i, x⟫_ℂ‖ ^ 2 := by
    have hv := norm_ne_zero_iff.mpr (show v i ≠ 0 from i.property)
    have he : (‖v i‖ : ℂ) • u i = v i := by simp [u, smul_smul, hv]
    have hw := mul_le_mul_of_nonneg_left (overlap i) (Real.exp_pos (ψ i)).le
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at hw
    unfold f
    rw [← he, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, mul_pow, ← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) hw
  have hu := unit.inner_products_summable x
  have hf : Summable (fun h : S => f h) :=
    .of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) bound hu
  have hh := (hasSum_subtype_iff_of_support_subset supp).mp hf.hasSum
  exact ⟨hh.summable, hh.tsum_eq.trans_le ((hf.tsum_le_tsum bound hu).trans
    (unit.tsum_inner_products_le x))⟩

variable [Fintype I]

/-- Sum of squared coefficients over a finite family of entries. -/
noncomputable def mass (x : I → H) (h : G) : ℝ := ∑ i, ‖⟪v h, x i⟫_ℂ‖ ^ 2

include orth overlap in
/-- Bessel's estimate summed over all entries. -/
theorem matrix_bessel (x : I → H) :
    Summable (fun h => Real.exp (ψ h) * mass v x h) ∧
      ∑' h, Real.exp (ψ h) * mass v x h ≤ ∑ i, ‖x i‖ ^ 2 := by
  let f := fun i h => Real.exp (ψ h) * ‖⟪v h, x i⟫_ℂ‖ ^ 2
  have hs : ∀ i ∈ Finset.univ, Summable (f i) :=
    fun i _ => (weighted_bessel ψ v orth overlap (x i)).1
  simp only [mass, Finset.mul_sum]
  refine ⟨summable_sum hs, ?_⟩
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_le_sum fun i _ => (weighted_bessel ψ v orth overlap (x i)).2

include orth overlap in
/-- The energy portion of Lemma 2.5. In the paper the two terms on the right
are the traces of `X` and `X²`, respectively. -/
theorem exponential_energy (x : I → H) (hψ : ∀ h, 0 ≤ ψ h) :
    (∑' h, ψ h * mass v x h) ≤ ∑' h, (Real.exp (ψ h) - 1) * mass v x h ∧
    (∑' h, (Real.exp (ψ h) - 1) * mass v x h) ≤ (∑ i, ‖x i‖ ^ 2) - ∑' h, mass v x h := by
  obtain ⟨hs, hb⟩ := matrix_bessel ψ v orth overlap x
  have pos (h : G) : 0 ≤ mass v x h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : Summable (mass v x) := by
    refine .of_nonneg_of_le pos ?_ hs
    intro h
    exact le_mul_of_one_le_left (pos _) (Real.one_le_exp (hψ h))
  have hsum : Summable (fun h => (Real.exp (ψ h) - 1) * mass v x h) := by
    simpa only [sub_mul, one_mul] using hs.sub hmass
  constructor
  · have hle (h : G) : ψ h * mass v x h ≤ (Real.exp (ψ h) - 1) * mass v x h :=
      mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (Real.add_one_le_exp _)) (pos _)
    have hlin : Summable (fun h => ψ h * mass v x h) :=
      .of_nonneg_of_le (fun h => mul_nonneg (hψ _) (pos _)) hle hsum
    exact hlin.tsum_le_tsum hle hsum
  · simp_rw [sub_mul, one_mul]
    rw [hs.tsum_sub hmass]
    exact sub_le_sub hb le_rfl

end Microstates.Energy
