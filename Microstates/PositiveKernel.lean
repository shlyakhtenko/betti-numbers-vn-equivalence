import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Matrix.PosDef
import Microstates.Displacement

open UniformSpace
open scoped RealInnerProductSpace

/-!
# A real orthogonal representation from a positive definite function

A positive kernel defines a possibly degenerate inner product on the finitely
supported functions. The separated completion is a real Hilbert space. Left
translation respects the form and so extends to an orthogonal group action.
-/

namespace Microstates.PositiveKernel

universe u
variable {G : Type u}

noncomputable section

/-- The bilinear form on finitely supported functions determined by K. -/
def form (K : Matrix G G ℝ) (x y : G →₀ ℝ) : ℝ :=
  x.sum fun i a ↦ y.sum fun j b ↦ a * K i j * b

theorem form_single (K : Matrix G G ℝ) (g h : G) :
    form K (Finsupp.single g 1) (Finsupp.single h 1) = K g h := by
  simp [form, Finsupp.sum_single_index]

/-- Positive semidefiniteness is exactly the positivity required before
passing to the separated completion. -/
@[implicit_reducible] def core {K : Matrix G G ℝ} (hK : K.PosSemidef) : PreInnerProductSpace.Core ℝ (G →₀ ℝ) where
  inner := form K
  conj_inner_symm x y := by
    change form K y x = form K x y
    unfold form
    rw [Finsupp.sum_comm]
    apply Finsupp.sum_congr
    intro i _
    apply Finsupp.sum_congr
    intro j _
    have h : K j i = K i j := hK.1.apply i j
    rw [h]
    ring
  re_inner_nonneg x := hK.2 x
  add_left x y z := by
    change form K (x + y) z = form K x z + form K y z
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left x y r := by
    change form K (r • x) y = r * form K x y
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, mul_assoc]

/-- The completion retains the original form, including when its kernel is nonzero. -/
theorem realize {K : Matrix G G ℝ} (hK : K.PosSemidef) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (v : (G →₀ ℝ) →ₗ[ℝ] H), DenseRange v ∧ ∀ x y, ⟪v x, v y⟫ = form K x y := by
  letI c := core hK
  letI : SeminormedAddCommGroup (G →₀ ℝ) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (G →₀ ℝ) := InnerProductSpace.ofCore c
  refine ⟨Completion (G →₀ ℝ), inferInstance, inferInstance, inferInstance,
    (Completion.toComplL (𝕜 := ℝ)).toLinearMap, Completion.denseRange_coe, ?_⟩
  intro x y
  exact Completion.inner_coe (𝕜 := ℝ) x y

variable [Group G]

/-- Left translation permutes the delta vectors. -/
def shift (g : G) : (G →₀ ℝ) ≃ₗ[ℝ] (G →₀ ℝ) := Finsupp.domLCongr (Equiv.mulLeft g)

theorem shift_apply (g : G) (x : G →₀ ℝ) (k : G) : shift g x k = x (g⁻¹ * k) := rfl

theorem shift_single (g h : G) :
    shift g (Finsupp.single h 1) = Finsupp.single (g * h) 1 :=
  Finsupp.equivMapDomain_single (Equiv.mulLeft g) h (1 : ℝ)

theorem shift_one (x : G →₀ ℝ) : shift 1 x = x := by
  ext k
  simp [shift_apply]

theorem shift_mul (g h : G) (x : G →₀ ℝ) : shift (g * h) x = shift g (shift h x) := by
  ext k
  simp [shift_apply, mul_assoc]

theorem form_shift (φ : G → ℝ) (g : G) (x y : G →₀ ℝ) :
    form (Matrix.of fun k h ↦ φ (k⁻¹ * h)) (shift g x) (shift g y) =
      form (Matrix.of fun k h ↦ φ (k⁻¹ * h)) x y := by
  have h (z : G →₀ ℝ) : shift g z = Finsupp.equivMapDomain (Equiv.mulLeft g) z := rfl
  have he (k l : G) : (Equiv.mulLeft g k)⁻¹ * Equiv.mulLeft g l = k⁻¹ * l := by
    change (g * k)⁻¹ * (g * l) = _
    simp [mul_assoc]
  simp only [form, h, Finsupp.sum_equivMapDomain, Matrix.of_apply, he]

/-- Every normalized real positive definite function is a unit vector coefficient. -/
theorem representation (φ : G → ℝ) (h1 : φ 1 = 1)
    (hφ : (Matrix.of fun g h ↦ φ (g⁻¹ * h)).PosSemidef) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (ρ : G →* H ≃ₗᵢ[ℝ] H) (ξ : H), ‖ξ‖ = 1 ∧ ∀ g, ⟪ξ, ρ g ξ⟫ = φ g := by
  obtain ⟨H, N, I, C, v, hd, hv⟩ := realize hφ
  have hn (g : G) (x : G →₀ ℝ) : ‖v (shift g x)‖ = ‖v x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hv, hv, form_shift]
  let U (g : G) := (shift g).extendOfIsometry v v hd hd (hn g)
  have hu (g : G) (x : G →₀ ℝ) : U g (v x) = v (shift g x) :=
    (shift g).extendOfIsometry_eq v v hd hd (hn g) x
  let ρ : G →* H ≃ₗᵢ[ℝ] H := {
    toFun := U
    map_one' := by
      apply LinearIsometryEquiv.ext
      intro y
      have he : ⇑(U 1) = id := hd.equalizer (U 1).continuous continuous_id (by
        funext x
        simp only [Function.comp_apply, hu, shift_one, id_eq])
      exact congrFun he y
    map_mul' := by
      intro g h
      apply LinearIsometryEquiv.ext
      intro y
      have he : ⇑(U (g * h)) = U g ∘ U h := hd.equalizer (U (g * h)).continuous
        ((U g).continuous.comp (U h).continuous) (by
          funext x
          simp only [Function.comp_apply, hu, shift_mul])
      exact congrFun he y }
  let ξ := v (Finsupp.single (1 : G) 1)
  refine ⟨H, N, I, C, ρ, ξ, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    simp only [ξ, hv, form_single, Matrix.of_apply, inv_one, one_mul, h1, one_pow]
  · intro g
    change ⟪ξ, U g ξ⟫ = φ g
    simp only [ξ, hu, shift_single, mul_one, hv, form_single, Matrix.of_apply, inv_one, one_mul]

/-- The associated squared displacement test. -/
theorem isTest (φ : G → ℝ) (h1 : φ 1 = 1)
    (hφ : (Matrix.of fun g h ↦ φ (g⁻¹ * h)).PosSemidef) :
    Displacement.IsTest (fun g ↦ 2 * (1 - φ g)) := by
  obtain ⟨H, N, I, C, ρ, ξ, hξ, hv⟩ := representation φ h1 hφ
  refine ⟨H, N, I, C, ρ, ξ, fun g ↦ ?_⟩
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, hξ, real_inner_comm, hv]
  ring

end
end Microstates.PositiveKernel
