import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Complexification of an orthogonal representation

On the Hilbert sum E ⊕ E, identify the pair (x,y) with x + iy. Complex
scalars act by their real two-by-two matrices. Applying an orthogonal map
in both coordinates is then unitary and preserves all real displacements.
-/

namespace Microstates.ComplexAction
open WithLp
open scoped ComplexConjugate RealInnerProductSpace

universe u
noncomputable section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "H" => WithLp 2 (E × E)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem pair_ext {x y : H} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (E × E)).injective (Prod.ext h₁ h₂)

local instance pairSMul : SMul ℂ H where
  smul c x := toLp 2 (c.re • x.fst - c.im • x.snd, c.im • x.fst + c.re • x.snd)

private theorem smul_fst (c : ℂ) (x : H) :
    (c • x).fst = c.re • x.fst - c.im • x.snd := rfl

private theorem smul_snd (c : ℂ) (x : H) :
    (c • x).snd = c.im • x.fst + c.re • x.snd := rfl

local instance pairModule : Module ℂ H where
  mul_smul c d x := by
    apply pair_ext <;> simp only [smul_fst, smul_snd, Complex.mul_re, Complex.mul_im] <;> module
  one_smul x := by apply pair_ext <;> simp [smul_fst, smul_snd]
  smul_zero c := by apply pair_ext <;> simp [smul_fst, smul_snd]
  smul_add c x y := by
    apply pair_ext <;> simp only [smul_fst, smul_snd, add_fst, add_snd] <;> module
  add_smul c d x := by
    apply pair_ext <;>
      simp only [smul_fst, smul_snd, add_fst, add_snd, Complex.add_re, Complex.add_im] <;> module
  zero_smul x := by apply pair_ext <;> simp [smul_fst, smul_snd]

local instance pairNormed : NormedSpace ℂ H where
  norm_smul_le c x := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [WithLp.prod_norm_sq_eq_of_L2, smul_fst, smul_snd, norm_sub_sq_real, norm_add_sq_real,
      mul_pow, Complex.sq_norm, Complex.normSq_apply, WithLp.prod_norm_sq_eq_of_L2]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    exact le_of_eq (by ring)

private def pairing (x y : H) : ℂ :=
  ⟨⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫, ⟪x.fst, y.snd⟫ - ⟪x.snd, y.fst⟫⟩

local instance pairInner : InnerProductSpace ℂ H where
  inner := pairing
  norm_sq_eq_re_inner x := by
    change ‖x‖ ^ 2 = (pairing x x).re
    simp only [pairing, WithLp.prod_norm_sq_eq_of_L2, real_inner_self_eq_norm_sq]
  conj_inner_symm x y := by
    change conj (pairing y x) = pairing x y
    apply Complex.ext
    · simp only [pairing, Complex.conj_re, real_inner_comm x.fst y.fst,
        real_inner_comm x.snd y.snd]
    · simp only [pairing, Complex.conj_im, real_inner_comm x.fst y.snd,
        real_inner_comm x.snd y.fst, neg_sub]
  add_left x y z := by
    change pairing (x + y) z = pairing x z + pairing y z
    apply Complex.ext <;>
      simp only [pairing, Complex.add_re, Complex.add_im, add_fst, add_snd, inner_add_left] <;>
      ring
  smul_left x y c := by
    change pairing (c • x) y = conj c * pairing x y
    apply Complex.ext <;>
      simp only [pairing, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        smul_fst, smul_snd, inner_sub_left, inner_add_left, real_inner_smul_left] <;>
      ring

/-- The two copies carry the same orthogonal map. -/
private def lift (T : E ≃ₗᵢ[ℝ] E) : H ≃ₗᵢ[ℂ] H where
  toFun x := toLp 2 (T x.fst, T x.snd)
  invFun x := toLp 2 (T.symm x.fst, T.symm x.snd)
  left_inv x := by apply pair_ext <;> simp
  right_inv x := by apply pair_ext <;> simp
  map_add' x y := by apply pair_ext <;> simp
  map_smul' c x := by apply pair_ext <;> simp [smul_fst, smul_snd]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(toLp 2 (T x.fst, T x.snd) : H)‖ ^ 2 = _
    simp [WithLp.prod_norm_sq_eq_of_L2]

variable {G : Type*} [Group G]

private def action (ρ : G →* E ≃ₗᵢ[ℝ] E) : G →* H ≃ₗᵢ[ℂ] H where
  toFun g := lift (ρ g)
  map_one' := by
    rw [map_one]
    apply LinearIsometryEquiv.ext
    intro x
    apply pair_ext <;> rfl
  map_mul' g h := by
    rw [map_mul]
    apply LinearIsometryEquiv.ext
    intro x
    apply pair_ext <;> rfl

/-- A real orthogonal orbit embeds isometrically in a complex unitary orbit.
The new Hilbert space is in the same universe as E. -/
theorem exists_action [CompleteSpace E] (ρ : G →* E ≃ₗᵢ[ℝ] E) (ξ : E) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
      (π : G →* V ≃ₗᵢ[ℂ] V) (z : V), ∀ g, ‖π g z - z‖ = ‖ρ g ξ - ξ‖ := by
  refine ⟨H, inferInstance, inferInstance, inferInstance, action ρ, toLp 2 (ξ, 0), ?_⟩
  intro g
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(toLp 2 (ρ g ξ, ρ g 0) : H) - toLp 2 (ξ, 0)‖ ^ 2 = _
  simp [WithLp.prod_norm_sq_eq_of_L2]

end
end Microstates.ComplexAction
