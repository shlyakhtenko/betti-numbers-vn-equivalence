import CStarAbsorption.FreeMomentUniqueness
import CStarAbsorption.CoarseSandwich
import CStarAbsorption.CoarseTrace
import Mathlib.Tactic.LinearCombination

/-! # Centered mixed moments for the divergence calculation -/
namespace CStarAbsorption
variable {I A : Type*} [Ring A] [Algebra ℂ A]
variable (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
  (hf : FreeFactorFamily S φ)
include hf

theorem free_centered_pair {i j : I} (hij : i ≠ j) {a b : A}
    (ha : a ∈ S i) (hb : b ∈ S j) (hca : φ a = 0) (hcb : φ b = 0) : φ (a * b) = 0 := by
  have hw := CenteredReducedWord.cons i a ha hca
    (CenteredReducedWord.cons j b hb hcb .nil (by simp))
    (by simpa using Ne.symm hij)
  simpa only [mul_one] using hf i _ hw

theorem free_factor_pair (hφ : φ 1 = 1) {i j : I} (hij : i ≠ j) {a b : A}
    (ha : a ∈ S i) (hb : b ∈ S j) : φ (a * b) = φ a * φ b := by
  have h := free_centered_pair S φ hf hij (center_mem_factor S φ ha)
    (center_mem_factor S φ hb) (center_functional_zero φ hφ a) (center_functional_zero φ hφ b)
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    map_sub, map_smul, hφ, smul_eq_mul, mul_one] at h
  linear_combination h

theorem free_centered_sandwich (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) {i j : I} (hij : i ≠ j) {a b c : A}
    (ha : a ∈ S i) (hb : b ∈ S j) (hc : c ∈ S i) (hcb : φ b = 0) :
    φ (a * b * c) = 0 := by
  rw [htr (a * b) c, ← mul_assoc,
    free_factor_pair S φ hf hφ hij ((S i).mul_mem hc ha) hb, hcb, mul_zero]

theorem free_centered_four {i j : I} (hij : i ≠ j) {a b c d : A}
    (ha : a ∈ S i) (hb : b ∈ S j) (hc : c ∈ S i) (hd : d ∈ S j)
    (hca : φ a = 0) (hcb : φ b = 0) (hcc : φ c = 0) (hcd : φ d = 0) :
    φ (a * b * c * d) = 0 := by
  have hw := CenteredReducedWord.cons i a ha hca
    (CenteredReducedWord.cons j b hb hcb
      (CenteredReducedWord.cons i c hc hcc
        (CenteredReducedWord.cons j d hd hcd .nil (by simp)) (by simpa using Ne.symm hij))
      (by simpa using hij)) (by simpa using Ne.symm hij)
  simpa only [mul_one, mul_assoc] using hf i _ hw

theorem free_four_centered_middle (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) {i j : I} (hij : i ≠ j) {a b c d : A}
    (ha : a ∈ S i) (hb : b ∈ S j) (hc : c ∈ S i) (hd : d ∈ S j)
    (hcb : φ b = 0) (hcd : φ d = 0) :
    φ (a * b * c * d) = φ a * φ c * φ (b * d) := by
  have h := free_centered_four S φ hf hij (center_mem_factor S φ ha) hb
    (center_mem_factor S φ hc) hd (center_functional_zero φ hφ a) hcb
    (center_functional_zero φ hφ c) hcd
  have habd : φ (a * b * d) = φ a * φ (b * d) := by
    rw [mul_assoc]
    exact free_factor_pair S φ hf hφ hij ha ((S j).mul_mem hb hd)
  have hbcd : φ (b * c * d) = φ c * φ (b * d) := by
    rw [htr (b * c) d, ← mul_assoc,
      free_factor_pair S φ hf hφ (Ne.symm hij) ((S j).mul_mem hd hb) hc,
      htr d b, mul_comm]
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    map_sub, map_smul, smul_eq_mul, habd, hbcd] at h
  linear_combination h

theorem free_four_centered_endpoints (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) {i j : I} (hij : i ≠ j) {a b c d : A}
    (ha : a ∈ S i) (hb : b ∈ S j) (hc : c ∈ S i) (hd : d ∈ S j)
    (hca : φ a = 0) (hcc : φ c = 0) :
    φ (a * b * c * d) = φ (a * c) * φ b * φ d := by
  rw [show a * b * c * d = a * (b * c * d) by simp only [mul_assoc], htr a]
  have h := free_four_centered_middle S φ hf hφ htr (Ne.symm hij) hb hc hd ha hcc hca
  rw [h]
  rw [htr c a]
  ring

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarRing A]
open scoped TensorProduct

theorem free_sandwich_trace_zero (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) {i j : I} (hij : i ≠ j)
    (ρ : B →⋆ₐ[ℂ] A) (hρ : ∀ b, ρ b ∈ S i) (z : A) (hz : z ∈ S j) (hcz : φ z = 0)
    (U : CoarseTensor B) : φ (coarseSandwich ρ z U) = 0 := by
  induction U using TensorProduct.induction_on with
  | zero => rw [(coarseSandwich ρ z).map_zero, φ.map_zero]
  | tmul a b =>
    change φ (coarseSandwich ρ z (a ⊗ₜ[ℂ] MulOpposite.op (MulOpposite.unop b))) = 0
    rw [coarseSandwich_tmul]
    exact free_centered_sandwich S φ hf hφ htr hij (hρ a) hz (hρ _) hcz
  | add U V hU hV => rw [map_add, map_add, hU, hV, add_zero]

theorem free_sandwich_centered_test (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) {i j : I} (hij : i ≠ j)
    (ρ : B →⋆ₐ[ℂ] A) (hρ : ∀ b, ρ b ∈ S i) (z k : A)
    (hz : z ∈ S j) (hk : k ∈ S j) (hcz : φ z = 0) (hck : φ k = 0)
    (U : CoarseTensor B) :
    φ (coarseSandwich ρ z U * k) =
      coarseTrace B (φ.comp ρ.toLinearMap) U * φ (z * k) := by
  induction U using TensorProduct.induction_on with
  | zero => rw [(coarseSandwich ρ z).map_zero, zero_mul, φ.map_zero,
      (coarseTrace B (φ.comp ρ.toLinearMap)).map_zero, zero_mul]
  | tmul a b =>
    change φ (coarseSandwich ρ z (a ⊗ₜ[ℂ] MulOpposite.op (MulOpposite.unop b)) * k) = _
    rw [coarseSandwich_tmul]
    have h := free_four_centered_middle S φ hf hφ htr hij (hρ a) hz (hρ (MulOpposite.unop b)) hk hcz hck
    change φ (ρ a * z * ρ (MulOpposite.unop b) * k) =
      coarseTrace B (φ.comp ρ.toLinearMap)
        (a ⊗ₜ[ℂ] MulOpposite.op (MulOpposite.unop b)) * φ (z * k)
    rw [coarseTrace_tmul]
    exact h
  | add U V hU hV => rw [map_add, add_mul, map_add, hU, hV, map_add, add_mul]

end CStarAbsorption
