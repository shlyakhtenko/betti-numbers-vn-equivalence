import CStarAbsorption.MixedBasisWords
import Mathlib.Data.List.Forall2

/-! # Extending ordered-product vanishing from generators to their spans -/

namespace CStarAbsorption

theorem product_vanishing_on_spans {A : Type*} [Ring A] [Algebra ℂ A]
    (f : A →ₗ[ℂ] ℂ) (sets : List (Set A))
    (hb : ∀ ys : List A, List.Forall₂ (fun y s => y ∈ s) ys sets → f ys.prod = 0)
    (xs : List A)
    (hx : List.Forall₂ (fun x s => x ∈ Submodule.span ℂ s) xs sets) :
    f xs.prod = 0 := by
  induction hx generalizing f with
  | nil => exact hb [] List.Forall₂.nil
  | @cons x s xs sets hx hxs ih =>
    change f (x * xs.prod) = 0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact ih (f.comp (LinearMap.mulLeft ℂ x))
        (fun ys hy => hb (x :: ys) (List.Forall₂.cons hx hy))
    | zero => simp only [zero_mul, map_zero]
    | add x y hx hy ihx ihy => simp only [add_mul, map_add, ihx, ihy, add_zero]
    | smul c x hx ihx => simp only [smul_mul_assoc, map_smul, ihx, smul_zero]

end CStarAbsorption
