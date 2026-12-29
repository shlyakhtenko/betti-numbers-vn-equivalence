import CStarAbsorption.MultiplicationODE
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-! # Unitarity for skew-adjoint multiplication equations -/
namespace CStarAbsorption
open scoped NNReal
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
  [StarRing B] [NormedStarGroup B] [StarModule ℝ B]

theorem skewMultiplicationODE_square_derivative (H U : ℝ → B) (t : ℝ)
    (hH : star (H t) = -H t) (hU : HasDerivAt U (H t * U t) t) :
    HasDerivAt (fun s => star (U s) * U s) 0 t := by
  have h := hU.star.mul hU
  convert h using 1
  simp only [star_mul, hH, mul_neg, neg_mul, mul_assoc, neg_add_cancel]

theorem skewMultiplicationODE_left_unitary (H U : ℝ → B) (ε : ℝ) (hε : 0 < ε)
    (hH : ∀ t, star (H t) = -H t) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : star (U t) * U t = 1 := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by constructor <;> linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Ioo (-ε) ε) (x := 0) (y := t)
    (fun u hu => (skewMultiplicationODE_square_derivative H U u (hH u) (hU u hu)).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) (convex_Ioo (-ε) ε) hzero ht
  simp only [hU0, star_one, mul_one, zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem skewMultiplicationODE_reverse_square_derivative (H U : ℝ → B) (t : ℝ)
    (hH : star (H t) = -H t) (hU : HasDerivAt U (H t * U t) t) :
    HasDerivAt (fun s => U s * star (U s))
      (H t * (U t * star (U t)) - (U t * star (U t)) * H t) t := by
  have h := hU.mul hU.star
  convert h using 1
  simp only [star_mul, hH, mul_neg, sub_eq_add_neg, mul_assoc]

omit [StarRing B] [NormedStarGroup B] [StarModule ℝ B] [NormedAlgebra ℝ B] in
theorem commutator_lipschitz (a : B) (K : ℝ≥0) (ha : ‖a‖ ≤ K) :
    LipschitzWith (2 * K) (fun x : B => a * x - x * a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  have he : (a * x - x * a) - (a * y - y * a) = a * (x - y) - (x - y) * a := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  calc
    _ ≤ ‖a * (x - y)‖ + ‖(x - y) * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖x - y‖ + ‖x - y‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (K : ℝ) * ‖x - y‖ + ‖x - y‖ * K := add_le_add
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring

theorem skewMultiplicationODE_right_unitary (H U : ℝ → B) (ε : ℝ) (hε : 0 < ε)
    (K : ℝ≥0) (hK : ∀ t, ‖H t‖ ≤ K)
    (hH : ∀ t, star (H t) = -H t) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : U t * star (U t) = 1 := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by constructor <;> linarith
  have h := ODE_solution_unique_of_mem_Ioo
    (v := fun t x => H t * x - x * H t) (s := fun _ => Set.univ) (K := 2 * K)
    (f := fun t => U t * star (U t)) (g := fun _ => (1 : B))
    (fun t _ => (commutator_lipschitz (H t) K (hK t)).lipschitzOnWith) hzero
    (fun t ht => ⟨skewMultiplicationODE_reverse_square_derivative H U t (hH t) (hU t ht), Set.mem_univ _⟩)
    (fun t _ => ⟨by simpa using hasDerivAt_const t (1 : B), Set.mem_univ _⟩)
    (by simp [hU0])
  exact h ht

theorem skewMultiplicationODE_norm [CStarRing B] [NormOneClass B]
    (H U : ℝ → B) (ε : ℝ) (hε : 0 < ε)
    (hH : ∀ t, star (H t) = -H t) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : ‖U t‖ = 1 := by
  have h := congrArg norm (skewMultiplicationODE_left_unitary H U ε hε hH hU0 hU t ht)
  rw [CStarRing.norm_star_mul_self, norm_one] at h
  nlinarith [norm_nonneg (U t)]

theorem skewMultiplicationODE_displacement [CStarRing B] [NormOneClass B]
    (H U : ℝ → B) (ε : ℝ) (hε : 0 < ε) (K : ℝ≥0) (hK : ∀ t, ‖H t‖ ≤ K)
    (hH : ∀ t, star (H t) = -H t) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : ‖U t - 1‖ ≤ |t| * K := by
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by constructor <;> linarith
  have hb (u : ℝ) (hu : u ∈ Set.Ioo (-ε) ε) : ‖H u * U u‖ ≤ K := by
    calc
      _ ≤ ‖H u‖ * ‖U u‖ := norm_mul_le _ _
      _ = ‖H u‖ := by rw [skewMultiplicationODE_norm H U ε hε hH hU0 hU u hu, mul_one]
      _ ≤ _ := hK u
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hU u hu).hasDerivWithinAt) hb (convex_Ioo (-ε) ε) hzero ht
  simpa only [hU0, sub_zero, Real.norm_eq_abs, mul_comm] using h

theorem skewMultiplicationODE_local_unitary_exists [CStarRing B] [NormOneClass B] [CompleteSpace B]
    (H : ℝ → B) (hH : Continuous H) (K : ℝ≥0) (hK : ∀ t, ‖H t‖ ≤ K)
    (hstar : ∀ t, star (H t) = -H t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : ℝ → B, U 0 = 1 ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t ∧
        star (U t) * U t = 1 ∧ U t * star (U t) = 1 ∧ ‖U t - 1‖ ≤ |t| * K := by
  obtain ⟨ε, hε, U, hU0, _, hU⟩ := multiplicationODE_local_exists H hH K hK
  refine ⟨ε, hε, U, hU0, ?_⟩
  intro t ht
  exact ⟨hU t ht, skewMultiplicationODE_left_unitary H U ε hε hstar hU0 hU t ht,
    skewMultiplicationODE_right_unitary H U ε hε K hK hstar hU0 hU t ht,
    skewMultiplicationODE_displacement H U ε hε K hK hstar hU0 hU t ht⟩

end CStarAbsorption
