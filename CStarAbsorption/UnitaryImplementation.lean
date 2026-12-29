import CStarAbsorption.SkewMultiplicationODE

/-! # Conjugation solves the commutator evolution equation -/
namespace CStarAbsorption
open scoped NNReal
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  [StarRing B] [NormedStarGroup B] [StarModule ℝ B]

theorem unitaryConjugation_hasDerivAt (H U : ℝ → B) (b : B) (t : ℝ)
    (hH : star (H t) = -H t) (hU : HasDerivAt U (H t * U t) t) :
    HasDerivAt (fun s => U s * b * star (U s))
      (H t * (U t * b * star (U t)) - (U t * b * star (U t)) * H t) t := by
  have h := (hU.mul_const b).mul hU.star
  convert h using 1
  simp only [star_mul, hH, mul_neg, sub_eq_add_neg, mul_assoc]

theorem unitaryConjugation_eq_trajectory (H U Y : ℝ → B) (b : B)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ≥0) (hK : ∀ t, ‖H t‖ ≤ K)
    (hH : ∀ t, star (H t) = -H t) (hU0 : U 0 = 1) (hY0 : Y 0 = b)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t)
    (hY : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt Y (H t * Y t - Y t * H t) t)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : Y t = U t * b * star (U t) := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by constructor <;> linarith
  have h := ODE_solution_unique_of_mem_Ioo
    (v := fun t x => H t * x - x * H t) (s := fun _ => Set.univ) (K := 2 * K)
    (f := Y) (g := fun t => U t * b * star (U t))
    (fun t _ => (commutator_lipschitz (H t) K (hK t)).lipschitzOnWith) hzero
    (fun t ht => ⟨hY t ht, Set.mem_univ _⟩)
    (fun t ht => ⟨unitaryConjugation_hasDerivAt H U b t (hH t) (hU t ht), Set.mem_univ _⟩)
    (by simp [hU0, hY0])
  exact h ht

end CStarAbsorption
