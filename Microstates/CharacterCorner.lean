import Microstates.CharacterBlocks

/-! An equivariant copy of a direct sum places each summand in its prescribed
character corner. -/
namespace Microstates.CharacterCorner
open Multiplicative CharacterBlocks
open scoped Classical
noncomputable section
variable {D A M : Type*} [AddCommGroup D] [Fintype D] [CStarAlgebra A] [CStarAlgebra M]
  (u : Multiplicative D →* unitary M)
local notation "C" => AddChar D ℂ
variable (θ : (AddChar D ℂ → A) →⋆ₐ[ℂ] M)
  (hθ : ∀ d : D, θ (fun χ => χ d • (1 : A)) = (u (ofAdd d)).val)

def put (χ : C) : A →ₗ[ℂ] M :=
  θ.toLinearMap.comp (LinearMap.single ℂ (fun _ : C => A) χ)

omit [Fintype D] in
theorem put_apply (χ : C) (x : A) : put θ χ x = θ (Pi.single χ x) := rfl

omit [Fintype D] in
theorem mul (χ : C) (x y : A) : put θ χ (x*y) = put θ χ x * put θ χ y := by
  simp only [put_apply,← map_mul]
  apply congrArg θ
  funext ψ
  by_cases h : ψ = χ
  · subst ψ; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype D] in
theorem adjoint (χ : C) (x : A) : put θ χ (star x) = star (put θ χ x) := by
  simp only [put_apply,← map_star]
  apply congrArg θ
  funext ψ
  by_cases h : ψ = χ
  · subst ψ; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype D] in
theorem injective (hin : Function.Injective θ) (χ : C) : Function.Injective (put θ χ) := by
  intro x y h
  simp only [put_apply] at h
  simpa using congrFun (hin h) χ

theorem decompose (X : C → A) : ∑ χ, put θ χ (X χ) = θ X := by
  simp only [put_apply,← map_sum]
  apply congrArg θ
  funext ψ
  rw [Finset.sum_apply,Finset.sum_eq_single ψ]
  · simp
  · exact fun χ _ h => Pi.single_eq_of_ne (Ne.symm h) _
  · simp

theorem trace (τ : A →ₗ[ℂ] ℂ) (σ : M →ₗ[ℂ] ℂ) (c : ℂ)
    (ht : ∀ X, σ (θ X) = c * ∑ ψ, τ (X ψ)) (χ : C) (x : A) :
    σ (put θ χ x) = c * τ x := by
  rw [put_apply,ht,Finset.sum_eq_single χ]
  · simp
  · intro ψ _ h
    rw [Pi.single_eq_of_ne h,map_zero]
  · simp

theorem generates (S : StarSubalgebra ℂ M) (h : ∀ χ, Set.range (put θ χ) ⊆ S) :
    Set.range θ ⊆ S := by
  rintro _ ⟨X,rfl⟩
  rw [← decompose θ X]
  exact S.sum_mem fun χ _ => h χ ⟨_,rfl⟩

theorem transfer (v : Multiplicative D →* unitary A) (l : A →ₗ[ℂ] M)
    (h : ∀ d, l (v d).val = (u d).val) (χ : C) :
    l (block v χ) = block u χ := by
  simp only [block,map_smul,map_sum,h]

include hθ

omit [Fintype D] in
theorem acts (χ : C) (x : A) (d : D) :
    (u (ofAdd d)).val * put θ χ x = χ d • put θ χ x := by
  rw [← hθ,put_apply,← map_mul,← map_smul]
  apply congrArg θ
  funext ψ
  by_cases h : ψ = χ
  · subst ψ; simp
  · simp [Pi.single_eq_of_ne h]

theorem disjoint (χ ψ : C) (x : A) (h : χ ≠ ψ) : block u χ * put θ ψ x = 0 := by
  by_contra hn
  apply h
  ext d
  have e := mul_assoc (block u χ) (u (ofAdd d)).val (put θ ψ x)
  rw [right,acts u θ hθ,smul_mul_assoc,mul_smul_comm] at e
  exact smul_left_injective ℂ hn e

theorem support (χ : C) (x : A) : block u χ * put θ χ x = put θ χ x := by
  have h := congrArg (fun z => z * put θ χ x) (total u)
  change (∑ ψ,block u ψ) * put θ χ x = 1 * put θ χ x at h
  rw [Finset.sum_mul,Finset.sum_eq_single χ,one_mul] at h
  · exact h
  · exact fun ψ _ h => disjoint u θ hθ ψ χ x h
  · simp

theorem project (χ : C) (X : C → A) : block u χ * θ X = put θ χ (X χ) := by
  rw [← decompose θ X,Finset.mul_sum,Finset.sum_eq_single χ]
  · exact support u θ hθ _ _
  · exact fun ψ _ h => disjoint u θ hθ χ ψ _ (Ne.symm h)
  · simp

theorem identity (χ : C) : put θ χ 1 = block u χ := by
  simpa using (project u θ hθ χ 1).symm

theorem right_support (χ : C) (x : A) : put θ χ x * block u χ = put θ χ x := by
  rw [← identity u θ hθ,← mul,mul_one]

end
end Microstates.CharacterCorner
