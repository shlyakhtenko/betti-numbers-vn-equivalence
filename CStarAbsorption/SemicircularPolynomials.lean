import CStarAbsorption.VacuumTrace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Sequence

/-! # Monic semicircular polynomials and the creation ladder

These polynomials obey P₀=1, P₁=X, Pₙ₊₂=XPₙ₊₁−Pₙ.
Their action is proved directly in the concrete operator model.
-/

namespace CStarAbsorption

open Complementation Polynomial

noncomputable def semicircularPolynomial : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => X
  | n + 2 => X * semicircularPolynomial (n + 1) - semicircularPolynomial n

noncomputable def wickOperator (G : Type*) [One G] (n : ℕ) :
    ListHilbert G →L[ℂ] ListHilbert G :=
  Polynomial.aeval (semicircularOperator G) (semicircularPolynomial n)

theorem wickOperator_zero (G : Type*) [One G] : wickOperator G 0 = 1 := by
  simp [wickOperator, semicircularPolynomial]

theorem wickOperator_one (G : Type*) [One G] :
    wickOperator G 1 = semicircularOperator G := by
  simp [wickOperator, semicircularPolynomial]

theorem wickOperator_step (G : Type*) [One G] (n : ℕ) :
    wickOperator G (n + 2) =
      semicircularOperator G * wickOperator G (n + 1) - wickOperator G n := by
  simp only [wickOperator, semicircularPolynomial, map_sub, map_mul, aeval_X]

theorem annihilation_creation_pow (G : Type*) [One G] (n : ℕ) :
    star (creation G) * creation G ^ (n + 1) = creation G ^ n := by
  rw [pow_succ', ← mul_assoc, annihilation_creation, one_mul]

theorem semicircular_creation_step (G : Type*) [One G] (n : ℕ) :
    semicircularOperator G * creation G ^ (n + 1) - creation G ^ n =
      creation G ^ (n + 2) := by
  rw [semicircularOperator, add_mul, annihilation_creation_pow, add_sub_cancel_right,
    ← pow_succ']

theorem wickOperator_on_kernel {G : Type*} [One G] (ξ : ListHilbert G)
    (hξ : star (creation G) ξ = 0) (n : ℕ) :
    wickOperator G n ξ = (creation G ^ n) ξ := by
  induction n using Nat.twoStepInduction with
  | zero => rw [wickOperator_zero, pow_zero]
  | one => simp only [wickOperator_one, semicircularOperator, ContinuousLinearMap.add_apply,
      hξ, add_zero, pow_one]
  | more n ih₀ ih₁ =>
    rw [wickOperator_step, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      ih₁, ih₀, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.sub_apply,
      semicircular_creation_step]

theorem creation_pow_vacuum (G : Type*) [One G] (n : ℕ) :
    (creation G ^ n) (vacuum G) = groupDelta ((1 : G), List.replicate n 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, creation_delta]
    rfl

theorem wickOperator_vacuum (G : Type*) [One G] (n : ℕ) :
    wickOperator G n (vacuum G) = groupDelta ((1 : G), List.replicate n 1) := by
  rw [wickOperator_on_kernel (vacuum G) (annihilation_singleton (1 : G)),
    creation_pow_vacuum]

theorem wickOperator_centered (G : Type*) [One G] (n : ℕ) :
    vacuumFunctional (wickOperator G (n + 1)) = 0 := by
  classical
  rw [vacuumFunctional, wickOperator_vacuum]
  simp only [vacuum, groupDelta_inner]
  simp [groupDelta_eq_single, lp.single_apply]

theorem semicircularPolynomial_monic_natDegree (n : ℕ) :
    (semicircularPolynomial n).Monic ∧ (semicircularPolynomial n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [semicircularPolynomial]
  | one => simp [semicircularPolynomial]
  | more n ih₀ ih₁ =>
    have hd : (X * semicircularPolynomial (n + 1)).natDegree = n + 2 := by
      rw [natDegree_X_mul ih₁.1.ne_zero, ih₁.2]
    have hlt : (semicircularPolynomial n).natDegree <
        (X * semicircularPolynomial (n + 1)).natDegree := by
      rw [ih₀.2, hd]
      omega
    constructor
    · exact (monic_X.mul ih₁.1).sub_of_left (degree_lt_degree hlt)
    · rw [semicircularPolynomial, natDegree_sub_eq_left_of_natDegree_lt hlt, hd]

theorem semicircularPolynomial_monic (n : ℕ) : (semicircularPolynomial n).Monic :=
  (semicircularPolynomial_monic_natDegree n).1

theorem semicircularPolynomial_natDegree (n : ℕ) :
    (semicircularPolynomial n).natDegree = n := (semicircularPolynomial_monic_natDegree n).2

noncomputable def semicircularSequence : Polynomial.Sequence ℂ where
  elems' := semicircularPolynomial
  degree_eq' n := by
    rw [degree_eq_natDegree (semicircularPolynomial_monic n).ne_zero,
      semicircularPolynomial_natDegree]

noncomputable def semicircularPolynomialBasis : Module.Basis ℕ ℂ (Polynomial ℂ) :=
  semicircularSequence.basis (fun n => by
    change IsUnit (semicircularPolynomial n).leadingCoeff
    rw [(semicircularPolynomial_monic n).leadingCoeff]
    exact isUnit_one)

theorem semicircularPolynomialBasis_apply (n : ℕ) :
    semicircularPolynomialBasis n = semicircularPolynomial n :=
  Polynomial.Sequence.basis_eq_self _ _ n

theorem wickOperator_trace (G : Type*) [One G] (n : ℕ) :
    vacuumFunctional (wickOperator G n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [wickOperator_zero, vacuumFunctional_one]
  | succ n => simpa using wickOperator_centered G n

theorem polynomial_vacuum_expectation {G : Type*} [One G] (p : Polynomial ℂ) :
    vacuumFunctional (Polynomial.aeval (semicircularOperator G) p) =
      semicircularPolynomialBasis.repr p 0 := by
  have h : (vacuumFunctionalCLM G).toLinearMap.comp
      (Polynomial.aeval (semicircularOperator G)).toLinearMap =
        semicircularPolynomialBasis.coord 0 := by
    apply semicircularPolynomialBasis.ext
    intro n
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      AlgHom.toLinearMap_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    rw [semicircularPolynomialBasis_apply]
    exact wickOperator_trace G n
  exact DFunLike.congr_fun h p

end CStarAbsorption
