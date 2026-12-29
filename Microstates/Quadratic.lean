import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Weighted quadratic tests on complex ℓ² in Lemma 2.4

The weight may be indexed by the group together with the two matrix indices.
The diagonal square root realizes the energy as a squared norm. This proves
continuity and convexity without requiring the indexing type to be countable.
-/

namespace Microstates.Quadratic

noncomputable section

variable {ι : Type*}
local notation "L₂" => lp (fun _ : ι ↦ ℂ) 2

/-- The quadratic form obtained by weighting squared coefficient norms. -/
def energy (ψ : ι → ℝ) (f : L₂) : ℝ := ∑' i, ψ i * ‖f i‖ ^ 2

variable {ψ : ι → ℝ} {M : ℝ}

/-- Multiplication by the square root of the weight, viewed as a real-linear operator. -/
def sqrtDiagonal (hb : ∀ i, ψ i ≤ M) : L₂ →L[ℝ] L₂ := by
  have h (f : L₂) (i : ι) : ‖Real.sqrt (ψ i) • f i‖ ≤ ‖(Real.sqrt M • f) i‖ := by
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hb i)) (norm_nonneg _)
  let d : L₂ →ₗ[ℝ] L₂ :=
    { toFun := fun f ↦ ⟨fun i ↦ Real.sqrt (ψ i) • f i,
        (lp.memℓp (Real.sqrt M • f)).mono' (h f)⟩
      map_add' := fun f g ↦ lp.ext (funext fun i ↦ smul_add (Real.sqrt (ψ i)) (f i) (g i))
      map_smul' := fun r f ↦ lp.ext (funext fun i ↦ smul_comm (Real.sqrt (ψ i)) r (f i)) }
  refine d.mkContinuous (Real.sqrt M) fun f ↦ ?_
  calc
    ‖d f‖ ≤ ‖Real.sqrt M • f‖ := lp.norm_mono (by norm_num) (h f)
    _ = Real.sqrt M * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg M)]

@[simp] theorem sqrtDiagonal_apply (hb : ∀ i, ψ i ≤ M) (f : L₂) (i : ι) :
    sqrtDiagonal hb f i = Real.sqrt (ψ i) • f i := rfl

/-- The series representing the form converges to the squared norm of the image. -/
theorem hasSum_energy (hp : ∀ i, 0 ≤ ψ i) (hb : ∀ i, ψ i ≤ M) (f : L₂) :
    HasSum (fun i ↦ ψ i * ‖f i‖ ^ 2) (‖sqrtDiagonal hb f‖ ^ 2) := by
  have h (g : L₂) : HasSum (fun i ↦ ‖g i‖ ^ 2) (‖g‖ ^ 2) := by
    convert! lp.hasSum_norm _ g using 1 <;> norm_cast
  refine (h (sqrtDiagonal hb f)).congr_fun fun i ↦ ?_
  rw [sqrtDiagonal_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hp i)]

theorem summable_energy (hp : ∀ i, 0 ≤ ψ i) (hb : ∀ i, ψ i ≤ M) (f : L₂) :
    Summable fun i ↦ ψ i * ‖f i‖ ^ 2 :=
  (hasSum_energy hp hb f).summable

theorem energy_eq_norm_sq (hp : ∀ i, 0 ≤ ψ i) (hb : ∀ i, ψ i ≤ M) (f : L₂) :
    energy ψ f = ‖sqrtDiagonal hb f‖ ^ 2 :=
  (hasSum_energy hp hb f).tsum_eq

theorem continuous_energy (hp : ∀ i, 0 ≤ ψ i) (hb : ∀ i, ψ i ≤ M) :
    Continuous (energy ψ) := by
  rw [show energy ψ = fun f ↦ ‖sqrtDiagonal hb f‖ ^ 2 from funext (energy_eq_norm_sq hp hb)]
  exact (sqrtDiagonal hb).continuous.norm.pow 2

theorem convexOn_energy (hp : ∀ i, 0 ≤ ψ i) (hb : ∀ i, ψ i ≤ M)
    {C : Set L₂} (hC : Convex ℝ C) : ConvexOn ℝ C (energy ψ) := by
  rw [show energy ψ = fun f ↦ ‖sqrtDiagonal hb f‖ ^ 2 from funext (energy_eq_norm_sq hp hb)]
  have h := (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set L₂))).pow
    (fun x _ ↦ norm_nonneg x) 2
  exact (h.comp_linearMap (sqrtDiagonal hb).toLinearMap).subset (fun _ _ ↦ Set.mem_univ _) hC

end

end Microstates.Quadratic
