import CStarAbsorption.RowColumnSpace
import CStarAbsorption.CoarseDerivation

/-! # The represented derivation on the coefficient algebra

This establishes the coefficient-algebra rule for the semicircular extension.
Extending it across the additional generator is a separate obligation.
-/
namespace CStarAbsorption

variable {A O : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring O] [Algebra ℂ O] [StarRing O]

noncomputable def sandwichDerivation (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (δ : CoarseDerivation A) : A →ₗ[ℂ] O :=
  (coarseSandwich ρ z).comp δ.toLinearMap

omit [StarModule ℂ A] in
theorem sandwichDerivation_apply (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (δ : CoarseDerivation A) (a : A) :
    sandwichDerivation ρ z δ a = coarseSandwich ρ z (δ.toLinearMap a) := rfl

omit [StarModule ℂ A] in
theorem sandwichDerivation_leibniz (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (δ : CoarseDerivation A) (a b : A) :
    sandwichDerivation ρ z δ (a * b) =
      ρ a * sandwichDerivation ρ z δ b + sandwichDerivation ρ z δ a * ρ b := by
  simp only [sandwichDerivation_apply, δ.leibniz', map_add,
    coarseSandwich_outer_left, coarseSandwich_outer_right]

theorem sandwichDerivation_star (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z)
    (δ : CoarseDerivation A) (hδ : coarseDerivationIsReal A δ) (a : A) :
    sandwichDerivation ρ z δ (star a) = star (sandwichDerivation ρ z δ a) := by
  rw [sandwichDerivation_apply, hδ a]
  have h := coarseSandwich_dagger ρ z (δ.toLinearMap a)
  rw [hz] at h
  exact h

omit [StarModule ℂ A] in
theorem sandwichDerivation_vanishes (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (δ : CoarseDerivation A) (a : A) (ha : δ.toLinearMap a = 0) :
    sandwichDerivation ρ z δ a = 0 := by
  rw [sandwichDerivation_apply, ha, (coarseSandwich ρ z).map_zero]

omit [StarModule ℂ A] in
theorem sandwichDerivation_inner (ρ : A →⋆ₐ[ℂ] O) (z : O)
    (δ : CoarseDerivation A) (Q : CoarseTensor A) (a : A)
    (ha : δ.toLinearMap a = coarseRight A Q a - coarseLeft A a Q) :
    sandwichDerivation ρ z δ a =
      coarseSandwich ρ z Q * ρ a - ρ a * coarseSandwich ρ z Q := by
  rw [sandwichDerivation_apply, ha, map_sub,
    coarseSandwich_outer_right, coarseSandwich_outer_left]

theorem coarseSandwich_skew (ρ : A →⋆ₐ[ℂ] O) (z : O) (hz : star z = z)
    (Q : CoarseTensor A) (hQ : coarseDagger A Q = -Q) :
    star (coarseSandwich ρ z Q) = -coarseSandwich ρ z Q := by
  have h := coarseSandwich_dagger ρ z Q
  rw [hz, hQ, map_neg] at h
  exact h.symm

omit [StarModule ℂ A] in
theorem representedDerivation_one (ρ : A →⋆ₐ[ℂ] O) (D : A →ₗ[ℂ] O)
    (hD : ∀ a b, D (a * b) = ρ a * D b + D a * ρ b) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, map_one, mul_one] at h
  exact add_eq_left.mp h.symm

omit [StarModule ℂ A] in
theorem representedDerivation_pow (ρ : A →⋆ₐ[ℂ] O) (D : A →ₗ[ℂ] O)
    (hD : ∀ a b, D (a * b) = ρ a * D b + D a * ρ b) (a : A) (n : ℕ) :
    D (a ^ n) = ∑ j ∈ Finset.range n, (ρ a) ^ j * D a * (ρ a) ^ (n - 1 - j) := by
  induction n with
  | zero => simp [representedDerivation_one ρ D hD]
  | succ n ih =>
    rw [pow_succ, hD, ih, map_pow, Finset.sum_mul, Finset.sum_range_succ]
    have hs : (∑ j ∈ Finset.range n, (ρ a) ^ j * D a * (ρ a) ^ (n - 1 - j) * ρ a) =
        ∑ j ∈ Finset.range n, (ρ a) ^ j * D a * (ρ a) ^ (n + 1 - 1 - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn := Finset.mem_range.mp hj
      have he : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [he, pow_succ, mul_assoc]
    rw [hs]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    exact add_comm _ _

omit [StarModule ℂ A] in
theorem representedDerivation_pow_negative (ρ : A →⋆ₐ[ℂ] O) (D : A →ₗ[ℂ] O)
    (hD : ∀ a b, D (a * b) = ρ a * D b + D a * ρ b)
    (a : A) (ξ : O) (ha : D a = -ξ) (n : ℕ) :
    D (a ^ n) = -(∑ j ∈ Finset.range n, (ρ a) ^ j * ξ * (ρ a) ^ (n - 1 - j)) := by
  rw [representedDerivation_pow ρ D hD, ha]
  simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]

variable {G : Type*} [Group G]

theorem gaussianDerivation_leibniz (δ : CoarseDerivation (reducedGroupAlgebra G))
    (a b : reducedGroupAlgebra G) :
    gaussianTensor G (δ.toLinearMap (a * b)) =
      reducedInclusionCLM G a * gaussianTensor G (δ.toLinearMap b) +
      gaussianTensor G (δ.toLinearMap a) * reducedInclusionCLM G b :=
  sandwichDerivation_leibniz (reducedInclusionAmbient G) (semicircularOperator G) δ a b

theorem gaussianDerivation_star (δ : CoarseDerivation (reducedGroupAlgebra G))
    (hδ : coarseDerivationIsReal _ δ) (a : reducedGroupAlgebra G) :
    gaussianTensor G (δ.toLinearMap (star a)) = star (gaussianTensor G (δ.toLinearMap a)) :=
  sandwichDerivation_star (reducedInclusionAmbient G) (semicircularOperator G)
    (semicircularOperator_selfadjoint G) δ hδ a

end CStarAbsorption
