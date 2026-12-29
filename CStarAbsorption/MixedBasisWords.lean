import CStarAbsorption.SemicircularPolynomials

/-! # Alternating group and centered semicircular basis words

A word has an optional initial P_a, blocks L_g P_(k+1), and a terminal group
letter L_h (possibly the identity). The block group letters are nonidentity.
This parametrization covers all four alternating endpoint patterns.
-/

namespace CStarAbsorption

open Complementation

theorem creation_pow_delta_succ {G : Type*} [One G] (n : ℕ) (w : ListWord G) :
    (creation G ^ (n + 1)) (groupDelta w) =
      groupDelta ((1 : G), List.replicate n 1 ++ wordList w) := by
  induction n with
  | zero => simp only [zero_add, pow_one, creation_delta, List.replicate_zero,
      List.nil_append, wordList, prependIdentity]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, creation_delta]
    rfl

def mixedBasisWord {G : Type*} [One G] : List (G × ℕ) → G → ListWord G
  | [], h => (h, [])
  | (g, n) :: xs, h => (g, List.replicate n 1 ++ wordList (mixedBasisWord xs h))

noncomputable def mixedBasisOperator {G : Type*} [Group G] :
    List (G × ℕ) → G → (ListHilbert G →L[ℂ] ListHilbert G)
  | [], h => listLeft G h
  | (g, n) :: xs, h => (listLeft G g * wickOperator G (n + 1)) * mixedBasisOperator xs h

theorem mixedBasisWord_annihilated {G : Type*} [Group G] (xs : List (G × ℕ))
    (h : G) (hne : ∀ q ∈ xs, q.1 ≠ 1) :
    star (creation G) (groupDelta (mixedBasisWord xs h)) = 0 := by
  cases xs with
  | nil => exact annihilation_singleton h
  | cons q xs => exact annihilation_nonidentity q.1 (hne q (List.mem_cons_self)) _

theorem mixedBasisOperator_vacuum {G : Type*} [Group G] (xs : List (G × ℕ))
    (h : G) (hne : ∀ q ∈ xs, q.1 ≠ 1) :
    mixedBasisOperator xs h (vacuum G) = groupDelta (mixedBasisWord xs h) := by
  induction xs with
  | nil => simp only [mixedBasisOperator, vacuum, listLeft_delta, mul_one, mixedBasisWord]
  | cons q xs ih =>
    have ht : ∀ r ∈ xs, r.1 ≠ 1 := fun r hr => hne r (List.mem_cons_of_mem q hr)
    rw [mixedBasisOperator, ContinuousLinearMap.mul_apply, ih ht,
      ContinuousLinearMap.mul_apply, wickOperator_on_kernel _ (mixedBasisWord_annihilated xs h ht),
      creation_pow_delta_succ, listLeft_delta]
    simp only [mul_one, mixedBasisWord]

theorem mixedBasisWord_ne_vacuum {G : Type*} [One G] (xs : List (G × ℕ)) (h : G)
    (hne : ∀ q ∈ xs, q.1 ≠ 1) (hn : xs ≠ [] ∨ h ≠ 1) :
    mixedBasisWord xs h ≠ (1, []) := by
  cases xs with
  | nil => simpa [mixedBasisWord] using hn.resolve_left (not_not_intro rfl)
  | cons q xs =>
    intro heq
    exact hne q List.mem_cons_self (congrArg Prod.fst heq)

theorem mixedBasisWord_trace_zero {G : Type*} [Group G] (a : ℕ)
    (xs : List (G × ℕ)) (h : G) (hne : ∀ q ∈ xs, q.1 ≠ 1)
    (hn : a ≠ 0 ∨ xs ≠ [] ∨ h ≠ 1) :
    vacuumFunctional (wickOperator G a * mixedBasisOperator xs h) = 0 := by
  classical
  rw [vacuumFunctional, ContinuousLinearMap.mul_apply, mixedBasisOperator_vacuum xs h hne,
    wickOperator_on_kernel _ (mixedBasisWord_annihilated xs h hne)]
  cases a with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply, vacuum, groupDelta_inner]
    simp [groupDelta_eq_single, lp.single_apply,
      mixedBasisWord_ne_vacuum xs h hne (hn.resolve_left (not_not_intro rfl))]
  | succ n =>
    rw [creation_pow_delta_succ]
    simp only [vacuum, groupDelta_inner]
    simp [groupDelta_eq_single, lp.single_apply, wordList]

noncomputable def centeredWickSpan (G : Type*) [One G] :
    Submodule ℂ (ListHilbert G →L[ℂ] ListHilbert G) :=
  Submodule.span ℂ (Set.range (fun n : ℕ => wickOperator G (n + 1)))

theorem polynomial_wick_expansion {G : Type*} [One G] (p : Polynomial ℂ) :
    Polynomial.aeval (semicircularOperator G) p =
      ∑ n ∈ (semicircularPolynomialBasis.repr p).support,
        (semicircularPolynomialBasis.repr p n) • wickOperator G n := by
  calc
    _ = Polynomial.aeval (semicircularOperator G)
        (Finsupp.linearCombination ℂ semicircularPolynomialBasis
          (semicircularPolynomialBasis.repr p)) :=
      congrArg (Polynomial.aeval (semicircularOperator G))
        (semicircularPolynomialBasis.linearCombination_repr p).symm
    _ = _ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        semicircularPolynomialBasis_apply, wickOperator]

theorem centered_polynomial_mem_wickSpan {G : Type*} [One G] (p : Polynomial ℂ)
    (hp : vacuumFunctional (Polynomial.aeval (semicircularOperator G) p) = 0) :
    Polynomial.aeval (semicircularOperator G) p ∈ centeredWickSpan G := by
  rw [polynomial_vacuum_expectation] at hp
  rw [polynomial_wick_expansion]
  apply Submodule.sum_mem
  intro n hn
  cases n with
  | zero => simp only [hp, zero_smul, Submodule.zero_mem]
  | succ n =>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

noncomputable def centeredGroupSpan (G : Type*) [Group G] :
    Submodule ℂ (ListHilbert G →L[ℂ] ListHilbert G) :=
  Submodule.span ℂ {x | ∃ g : G, g ≠ 1 ∧ x = listLeft G g}

theorem listPolynomial_vacuum {G : Type*} [Group G] (p : MonoidAlgebra ℂ G) :
    vacuumFunctional (listPolynomial G p) = p 1 := by
  classical
  change vacuumFunctionalCLM G (listPolynomial G p) = p 1
  rw [listPolynomial, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, map_sum, map_smul, vacuumFunctionalCLM_apply,
    smul_eq_mul]
  change (∑ g ∈ p.support, p g * vacuumFunctional (listLeft G g)) = p 1
  simp [vacuumFunctional_listLeft]
  intro h
  exact h.symm

theorem centered_group_polynomial_mem_span {G : Type*} [Group G]
    (p : MonoidAlgebra ℂ G) (hp : vacuumFunctional (listPolynomial G p) = 0) :
    listPolynomial G p ∈ centeredGroupSpan G := by
  classical
  rw [listPolynomial_vacuum] at hp
  rw [listPolynomial, MonoidAlgebra.lift_apply]
  apply Submodule.sum_mem
  intro g hg
  by_cases hg1 : g = 1
  · subst g
    simp only [hp, zero_smul, Submodule.zero_mem]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg1, rfl⟩)

end CStarAbsorption
