import CStarAbsorption.CoarseTensor

/-! # Tensor sandwich maps into a represented star algebra -/
namespace CStarAbsorption

open scoped TensorProduct
open MulOpposite

variable {A O : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]

noncomputable def coarseSandwich (ρ : A →⋆ₐ[ℂ] O) (z : O) : CoarseTensor A →ₗ[ℂ] O :=
  (LinearMap.mul' ℂ O).comp
    (TensorProduct.map ((LinearMap.mulRight ℂ z).comp ρ.toLinearMap)
      (ρ.toLinearMap.comp (opLinearEquiv ℂ).symm.toLinearMap))

omit [StarModule ℂ A] [StarModule ℂ O] in
theorem coarseSandwich_tmul (ρ : A →⋆ₐ[ℂ] O) (z : O) (a b : A) :
    coarseSandwich ρ z (a ⊗ₜ[ℂ] op b) = ρ a * z * ρ b := by
  simp [coarseSandwich]

omit [StarModule ℂ A] [StarModule ℂ O] in
theorem coarseSandwich_add_target (ρ : A →⋆ₐ[ℂ] O) (z w : O) (U : CoarseTensor A) :
    coarseSandwich ρ (z + w) U = coarseSandwich ρ z U + coarseSandwich ρ w U := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coarseSandwich, mul_add, add_mul]
  | add U V hU hV => simp only [map_add, hU, hV]; abel

omit [StarModule ℂ O] in
theorem coarseSandwich_dagger (ρ : A →⋆ₐ[ℂ] O) (z : O) (U : CoarseTensor A) :
    coarseSandwich ρ (star z) (coarseDagger A U) = star (coarseSandwich ρ z U) := by
  induction U using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coarseDagger_tmul, coarseSandwich, star_mul, map_star, mul_assoc]
  | add U V hU hV => simp only [map_add, star_add, hU, hV]

omit [StarModule ℂ A] [StarModule ℂ O] in
theorem sandwich_creation_gram (ρ : A →⋆ₐ[ℂ] O) (l : O) (τ : A →ₗ[ℂ] ℂ)
    (hc : ∀ x, star l * ρ x * l = τ x • (1 : O)) (a b c d : A) :
    star (ρ a * l * ρ b) * (ρ c * l * ρ d) =
      ρ (star b) * (τ (star a * c) • (1 : O)) * ρ d := by
  calc
    _ = ρ (star b) * (star l * ρ (star a * c) * l) * ρ d := by
      simp only [star_mul, map_mul, map_star, mul_assoc]
    _ = _ := by rw [hc]

omit [StarModule ℂ A] [StarModule ℂ O] in
theorem sandwich_annihilation_gram (ρ : A →⋆ₐ[ℂ] O) (l : O) (τ : A →ₗ[ℂ] ℂ)
    (hc : ∀ x, star l * ρ x * l = τ x • (1 : O)) (a b c d : A) :
    (ρ a * star l * ρ b) * star (ρ c * star l * ρ d) =
      ρ a * (τ (b * star d) • (1 : O)) * ρ (star c) := by
  calc
    _ = ρ a * (star l * ρ (b * star d) * l) * ρ (star c) := by
      simp only [star_mul, star_star, map_mul, map_star, mul_assoc]
    _ = _ := by rw [hc]

omit [StarModule ℂ A] [StarModule ℂ O] in
theorem sandwich_creation_sum_gram {I : Type*} (s : Finset I)
    (ρ : A →⋆ₐ[ℂ] O) (l : O) (τ : A →ₗ[ℂ] ℂ)
    (hc : ∀ x, star l * ρ x * l = τ x • (1 : O)) (a b : I → A) :
    star (∑ i ∈ s, ρ (a i) * l * ρ (b i)) * (∑ j ∈ s, ρ (a j) * l * ρ (b j)) =
      ∑ i ∈ s, ∑ j ∈ s, ρ (star (b i)) * (τ (star (a i) * a j) • (1 : O)) * ρ (b j) := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, sandwich_creation_gram ρ l τ hc]
  rw [Finset.sum_comm]

omit [StarModule ℂ A] [StarModule ℂ O] in
theorem sandwich_annihilation_sum_gram {I : Type*} (s : Finset I)
    (ρ : A →⋆ₐ[ℂ] O) (l : O) (τ : A →ₗ[ℂ] ℂ)
    (hc : ∀ x, star l * ρ x * l = τ x • (1 : O)) (a b : I → A) :
    (∑ i ∈ s, ρ (a i) * star l * ρ (b i)) * star (∑ j ∈ s, ρ (a j) * star l * ρ (b j)) =
      ∑ i ∈ s, ∑ j ∈ s, ρ (a i) * (τ (b i * star (b j)) • (1 : O)) * ρ (star (a j)) := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, sandwich_annihilation_gram ρ l τ hc]
  rw [Finset.sum_comm]

end CStarAbsorption
