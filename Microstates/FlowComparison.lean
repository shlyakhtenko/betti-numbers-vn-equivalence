import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Microstates.FlowComparison
open NormedSpace
variable {A E : Type*} [CStarAlgebra A] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem estimate (L : A →L[ℝ] E)
    (hL : ∀ u ∈ unitary A, ∀ a, ‖L (u*a)‖ = ‖L a‖)
    (α : ℝ → (A ≃⋆ₐ[ℂ] A)) (h0 : ∀ a, α 0 a = a)
    (ht : ∀ t a, ‖L (α t a)‖ = ‖L a‖)
    (x y s : A) (hs : s ∈ skewAdjoint A) (hf : ∀ t, α t s = s)
    (hd : ∀ t, HasDerivAt (fun u => α u x) (α t y) t) :
    ‖L (α 1 x - exp s * x)‖ ≤ ‖L (y - s*x)‖ := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let f (t : ℝ) := exp (t • (-s)) * α t x
  have deriv (t : ℝ) : HasDerivAt (fun u => L (f u))
      (L (exp (t • (-s)) * α t (y - s*x))) t := by
    have d := (hasDerivAt_exp_smul_const (-s) t).mul (hd t)
    have eq : exp (t • (-s)) * -s * α t x + exp (t • (-s)) * α t y =
        exp (t • (-s)) * α t (y - s*x) := by
      rw [map_sub,map_mul,hf,mul_neg,neg_mul,mul_assoc,mul_sub,sub_eq_neg_add]
    rw [eq] at d
    exact L.hasFDerivAt.comp_hasDerivAt t d
  have bound (t : ℝ) : ‖L (exp (t • (-s)) * α t (y - s*x))‖ ≤ ‖L (y - s*x)‖ := by
    rw [hL (exp (t • (-s))) (exp_mem_unitary_of_mem_skewAdjoint (by
      rw [skewAdjoint.mem_iff,star_smul,star_neg,skewAdjoint.mem_iff.mp hs]
      simp)),ht]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (x := (0:ℝ)) (y := 1)
    (fun t _ => (deriv t).hasDerivWithinAt) (C := ‖L (y - s*x)‖)
    (fun t _ => bound t) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rw [← hL (exp (-s)) (exp_mem_unitary_of_mem_skewAdjoint (neg_mem hs)),mul_sub,← mul_assoc,
    ← exp_add_of_commute (Commute.refl s).neg_left,neg_add_cancel,exp_zero,one_mul]
  simpa [f,h0,← map_sub] using h

end Microstates.FlowComparison
