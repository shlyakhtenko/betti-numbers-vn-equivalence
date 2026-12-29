import Microstates.CubicExp
import Microstates.BlockProduct

namespace Microstates.TraceEuler
open CStarAbsorption BlockProduct SplitRefinement NormedSpace
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)

theorem localError {x : A} (hx : x ∈ skewAdjoint A) (hz : τ.positiveMap x = 0) :
    ‖τ.positiveMap (exp x) - (1 + (1/2:ℂ) * τ.positiveMap (x*x))‖ ≤ ‖tr τ‖ * ‖x‖^3 := by
  have h := ((tr τ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (CubicExp.cubic hx) (norm_nonneg (tr τ)))
  change ‖τ.positiveMap (exp x - 1 - x - (1/2:ℝ) • (x*x))‖ ≤ _ at h
  rw [← Complex.coe_smul,map_sub,map_sub,map_sub,τ.normalized,hz,sub_zero,
    map_smul,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    sub_sub] at h
  exact h

theorem accumulate [Nontrivial A] (v : ℕ → A) (hu : ∀ i, v i ∈ unitary A)
    (hf : ∀ i, τ.positiveMap (v i * product v i) =
      τ.positiveMap (v i) * τ.positiveMap (product v i))
    (z : ℂ) (hz : ‖z‖ ≤ 1) (r : ℝ) (he : ∀ i, ‖τ.positiveMap (v i) - z‖ ≤ r)
    (n : ℕ) : ‖τ.positiveMap (product v n) - z^n‖ ≤ n * (r * ‖tr τ‖) := by
  induction n with
  | zero => simp [product,τ.normalized]
  | succ n ih =>
    have hp : ‖τ.positiveMap (product v n)‖ ≤ ‖tr τ‖ := by
      have h := (tr τ).le_opNorm (product v n)
      rwa [CStarRing.norm_of_mem_unitary (unit v hu n),mul_one] at h
    rw [product,hf,pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    rw [show τ.positiveMap (v n)*τ.positiveMap (product v n) - z*z^n =
      (τ.positiveMap (v n) - z)*τ.positiveMap (product v n) +
        z*(τ.positiveMap (product v n) - z^n) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (he n) hp (norm_nonneg _) ((norm_nonneg _).trans (he n)))
      ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)

end
end Microstates.TraceEuler
