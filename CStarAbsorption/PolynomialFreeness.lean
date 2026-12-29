import CStarAbsorption.MultilinearVanishing

/-! # Alternating centered polynomial products

The Boolean index selects group (true) and semicircular (false) factors.
-/

namespace CStarAbsorption

open Complementation

noncomputable def centeredBasisSet (G : Type*) [Group G] (b : Bool) :
    Set (ListHilbert G →L[ℂ] ListHilbert G) :=
  if b then {x | ∃ g : G, g ≠ 1 ∧ x = listLeft G g}
  else Set.range (fun n : ℕ => wickOperator G (n + 1))

noncomputable def alternatingBasisSets (G : Type*) [Group G] :
    Bool → ℕ → List (Set (ListHilbert G →L[ℂ] ListHilbert G))
  | _, 0 => []
  | b, n + 1 => centeredBasisSet G b :: alternatingBasisSets G (!b) n

theorem group_start_basis_normal_form {G : Type*} [Group G] (n : ℕ) :
    ∀ ys : List (ListHilbert G →L[ℂ] ListHilbert G),
    List.Forall₂ (fun y s => y ∈ s) ys (alternatingBasisSets G true n) →
    ∃ xs h, (∀ q ∈ xs, q.1 ≠ 1) ∧ ys.prod = mixedBasisOperator xs h ∧
      (n = 0 ∨ xs ≠ [] ∨ h ≠ 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro ys hrel
    cases hrel
    exact ⟨[], 1, by simp, by simp [mixedBasisOperator, listLeft_one], Or.inl rfl⟩
  | one =>
    intro ys hrel
    rcases List.forall₂_cons_right_iff.mp hrel with ⟨y, tail, hy, ht, rfl⟩
    cases ht
    change ∃ g : G, g ≠ 1 ∧ y = listLeft G g at hy
    obtain ⟨g, hg, rfl⟩ := hy
    exact ⟨[], g, by simp, by simp [mixedBasisOperator], Or.inr (Or.inr hg)⟩
  | more n ih₀ ih₁ =>
    intro ys hrel
    rcases List.forall₂_cons_right_iff.mp hrel with ⟨y, tail, hy, ht, rfl⟩
    rcases List.forall₂_cons_right_iff.mp ht with ⟨z, rest, hz, hr, rfl⟩
    change ∃ g : G, g ≠ 1 ∧ y = listLeft G g at hy
    obtain ⟨g, hg, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    obtain ⟨xs, h, hxs, heq, hn⟩ := ih₀ rest hr
    refine ⟨(g, k) :: xs, h, ?_, ?_, Or.inr (Or.inl (List.cons_ne_nil _ _))⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hg
      · exact hxs q hq
    · simp only [List.prod_cons, heq, mixedBasisOperator, mul_assoc]

theorem alternating_basis_trace_zero {G : Type*} [Group G]
    (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (ys : List (ListHilbert G →L[ℂ] ListHilbert G))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (alternatingBasisSets G b n)) :
    vacuumFunctional ys.prod = 0 := by
  cases b with
  | true =>
    obtain ⟨xs, h, hxs, heq, hnon⟩ := group_start_basis_normal_form n ys hy
    rw [heq]
    simpa only [wickOperator_zero, one_mul] using
      mixedBasisWord_trace_zero 0 xs h hxs (Or.inr (hnon.resolve_left hn))
  | false =>
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      rcases List.forall₂_cons_right_iff.mp hy with ⟨y, tail, hmem, ht, rfl⟩
      change y ∈ Set.range (fun k : ℕ => wickOperator G (k + 1)) at hmem
      obtain ⟨k, rfl⟩ := hmem
      obtain ⟨xs, h, hxs, heq, _⟩ := group_start_basis_normal_form n tail ht
      rw [List.prod_cons, heq]
      exact mixedBasisWord_trace_zero (k + 1) xs h hxs (Or.inl (Nat.succ_ne_zero k))

theorem alternating_centered_spans_trace_zero {G : Type*} [Group G]
    (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (ys : List (ListHilbert G →L[ℂ] ListHilbert G))
    (hy : List.Forall₂ (fun y s => y ∈ Submodule.span ℂ s)
      ys (alternatingBasisSets G b n)) :
    vacuumFunctional ys.prod = 0 :=
  product_vanishing_on_spans (vacuumFunctionalCLM G).toLinearMap
    (alternatingBasisSets G b n) (alternating_basis_trace_zero b n hn) ys hy

noncomputable def centeredPolynomialSet (G : Type*) [Group G] (b : Bool) :
    Set (ListHilbert G →L[ℂ] ListHilbert G) :=
  if b then {x | ∃ p : MonoidAlgebra ℂ G, x = listPolynomial G p ∧ vacuumFunctional x = 0}
  else {x | ∃ p : Polynomial ℂ,
    x = Polynomial.aeval (semicircularOperator G) p ∧ vacuumFunctional x = 0}

theorem centeredPolynomialSet_subset_span (G : Type*) [Group G] (b : Bool) :
    centeredPolynomialSet G b ⊆ Submodule.span ℂ (centeredBasisSet G b) := by
  intro x hx
  cases b with
  | false =>
    change ∃ p : Polynomial ℂ,
      x = Polynomial.aeval (semicircularOperator G) p ∧ vacuumFunctional x = 0 at hx
    obtain ⟨p, rfl, hp⟩ := hx
    exact centered_polynomial_mem_wickSpan p hp
  | true =>
    change ∃ p : MonoidAlgebra ℂ G, x = listPolynomial G p ∧ vacuumFunctional x = 0 at hx
    obtain ⟨p, rfl, hp⟩ := hx
    exact centered_group_polynomial_mem_span p hp

noncomputable def alternatingPolynomialSets (G : Type*) [Group G] :
    Bool → ℕ → List (Set (ListHilbert G →L[ℂ] ListHilbert G))
  | _, 0 => []
  | b, n + 1 => centeredPolynomialSet G b :: alternatingPolynomialSets G (!b) n

theorem alternating_polynomial_mem_spans {G : Type*} [Group G] (b : Bool) (n : ℕ)
    (ys : List (ListHilbert G →L[ℂ] ListHilbert G))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (alternatingPolynomialSets G b n)) :
    List.Forall₂ (fun y s => y ∈ Submodule.span ℂ s) ys (alternatingBasisSets G b n) := by
  induction n generalizing b ys with
  | zero =>
    cases hy
    exact List.Forall₂.nil
  | succ n ih =>
    rcases List.forall₂_cons_right_iff.mp hy with ⟨y, tail, hmem, ht, rfl⟩
    exact List.Forall₂.cons (centeredPolynomialSet_subset_span G b hmem) (ih (!b) tail ht)

/-- Every nonempty alternating product of centered group and semicircular polynomials has
zero vacuum expectation. Both choices of first factor and both endpoint patterns are covered. -/
theorem alternating_centered_polynomials_trace_zero {G : Type*} [Group G]
    (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (ys : List (ListHilbert G →L[ℂ] ListHilbert G))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (alternatingPolynomialSets G b n)) :
    vacuumFunctional ys.prod = 0 :=
  alternating_centered_spans_trace_zero b n hn ys (alternating_polynomial_mem_spans b n ys hy)

end CStarAbsorption
