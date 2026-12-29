import CStarAbsorption.ClosureVanishing
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-! # Vacuum moments via the rank-one right-creation commutator -/

namespace CStarAbsorption

open Complementation

theorem semicircular_rightCreation_boundary (G : Type*) [Group G] :
    semicircularOperator G * rightCreation G - rightCreation G * semicircularOperator G =
      vacuumProjection G := by
  rw [semicircularOperator, add_mul, mul_add, left_right_creation_commute]
  simpa only [add_sub_add_left_eq_sub] using annihilation_rightCreation_boundary G

theorem pow_commutator_sum {A : Type*} [Ring A] (a b c : A) (h : a * b - b * a = c)
    (n : ℕ) :
    a ^ n * b - b * a ^ n =
      ∑ i ∈ Finset.range n, a ^ i * c * a ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    have hh : a ^ (n + 1) * b - b * a ^ (n + 1) =
        a * (a ^ n * b - b * a ^ n) + (a * b - b * a) * a ^ n := by
      rw [pow_succ']
      noncomm_ring
    rw [hh, ih, h, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ']
    simp only [mul_assoc, Nat.sub_sub, Nat.add_comm]

theorem vacuumFunctional_projection_mul {G : Type*} [One G]
    (x y : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (x * vacuumProjection G * y) =
      vacuumFunctional x * vacuumFunctional y := by
  simp only [vacuumFunctional, ContinuousLinearMap.mul_apply, vacuumProjection,
    InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]
  exact mul_comm _ _

theorem vacuumFunctional_rightCreation_mul {G : Type*} [Group G]
    (x : ListHilbert G →L[ℂ] ListHilbert G) :
    vacuumFunctional (rightCreation G * x) = 0 := by
  rw [vacuumFunctional, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (star (rightCreation G) (vacuum G)) (x (vacuum G)) = 0
  rw [vacuum, rightAnnihilation_singleton, inner_zero_left]

theorem rightCreation_vacuum_eq_semicircular (G : Type*) [Group G] :
    rightCreation G (vacuum G) = semicircularOperator G (vacuum G) := by
  simp only [semicircularOperator, ContinuousLinearMap.add_apply, vacuum,
    annihilation_singleton, add_zero, rightCreation_delta, creation_delta]
  rfl

noncomputable def semicircularMoment (G : Type*) [Group G] (n : ℕ) : ℂ :=
  vacuumFunctional (semicircularOperator G ^ n)

theorem semicircularMoment_zero (G : Type*) [Group G] : semicircularMoment G 0 = 1 := by
  simp only [semicircularMoment, pow_zero, vacuumFunctional_one]

theorem semicircularMoment_one (G : Type*) [Group G] : semicircularMoment G 1 = 0 := by
  simpa only [semicircularMoment, pow_one, Nat.zero_add, wickOperator_one] using wickOperator_centered G 0

theorem semicircularMoment_convolution (G : Type*) [Group G] (n : ℕ) :
    semicircularMoment G (n + 2) =
      ∑ i ∈ Finset.range (n + 1), semicircularMoment G i * semicircularMoment G (n - i) := by
  have h := congrArg (vacuumFunctionalCLM G)
    (pow_commutator_sum (semicircularOperator G) (rightCreation G) (vacuumProjection G)
      (semicircular_rightCreation_boundary G) (n + 1))
  simp only [map_sub, map_sum, vacuumFunctionalCLM_apply,
    vacuumFunctional_rightCreation_mul, sub_zero, vacuumFunctional_projection_mul,
    Nat.add_sub_cancel] at h
  simp only [semicircularMoment]
  rw [← h]
  simp only [vacuumFunctional, ContinuousLinearMap.mul_apply,
    rightCreation_vacuum_eq_semicircular]
  rw [← ContinuousLinearMap.mul_apply, ← pow_succ]

theorem semicircularMoment_odd (G : Type*) [Group G] (n : ℕ) (hn : n % 2 = 1) :
    semicircularMoment G n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      cases n with
      | zero => exact semicircularMoment_one G
      | succ n =>
        rw [semicircularMoment_convolution]
        apply Finset.sum_eq_zero
        intro i hi
        have hle := Finset.mem_range.mp hi
        by_cases hi2 : i % 2 = 1
        · rw [ih i (by omega) hi2, zero_mul]
        · rw [ih (n - i) (by omega) (by omega), mul_zero]

theorem sum_range_even_terms (f : ℕ → ℂ) (hf : ∀ k, f (2 * k + 1) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), f i = ∑ i ∈ Finset.range (n + 1), f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hf, add_zero, ih,
      Finset.sum_range_succ (fun i => f (2 * i)) (n + 1)]
    simp only [Nat.mul_add, Nat.mul_one]

theorem semicircularMoment_even_convolution (G : Type*) [Group G] (n : ℕ) :
    semicircularMoment G (2 * (n + 1)) =
      ∑ i ∈ Finset.range (n + 1),
        semicircularMoment G (2 * i) * semicircularMoment G (2 * (n - i)) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, semicircularMoment_convolution]
  rw [sum_range_even_terms _ (fun k => by
    rw [semicircularMoment_odd G (2 * k + 1) (by omega), zero_mul])]
  simp only [Nat.mul_sub_left_distrib]

theorem semicircularMoment_even (G : Type*) [Group G] (n : ℕ) :
    semicircularMoment G (2 * n) = (catalan n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [semicircularMoment_zero]
    | succ n =>
      rw [semicircularMoment_even_convolution, catalan_succ, Nat.cast_sum]
      rw [← Finset.sum_range (fun i => ((catalan i * catalan (n - i) : ℕ) : ℂ))]
      apply Finset.sum_congr rfl
      intro i hi
      have hle := Finset.mem_range.mp hi
      rw [ih i (by omega), ih (n - i) (by omega), Nat.cast_mul]

theorem semicircularMoment_even_closed_form (G : Type*) [Group G] (n : ℕ) :
    semicircularMoment G (2 * n) = (n.centralBinom : ℂ) / (n + 1) := by
  rw [semicircularMoment_even]
  apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero n)).2
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.mul_comm] at h
  exact_mod_cast h

end CStarAbsorption
