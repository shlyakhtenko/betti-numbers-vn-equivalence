import CStarAbsorption.GeneralHeadKernel
import CStarAbsorption.MultilinearVanishing

/-! Alternating centered head and positive Wick words have zero vacuum expectation. -/
namespace CStarAbsorption
open Complementation
variable {I : Type*} [One I]

inductive CenteredHeadWickWord : Bool → List (ListHilbert I →L[ℂ] ListHilbert I) → Prop where
  | nil (b : Bool) : CenteredHeadWickWord b []
  | head (T : GroupHilbert I →L[ℂ] GroupHilbert I) (hT : pointedHeadState I T = 0)
      {xs} (hxs : CenteredHeadWickWord false xs) :
      CenteredHeadWickWord true (headAmplification T :: xs)
  | wick (n : ℕ) {xs} (hxs : CenteredHeadWickWord true xs) :
      CenteredHeadWickWord false (wickOperator I (n + 1) :: xs)

theorem centeredHeadWickWord_vector {b : Bool}
    {xs : List (ListHilbert I →L[ℂ] ListHilbert I)} (h : CenteredHeadWickWord b xs) :
    (b = true → star (creation I) (xs.prod (vacuum I)) = 0) ∧
    (b = false → xs ≠ [] → ∃ η, xs.prod (vacuum I) = creation I η) ∧
    (xs ≠ [] → inner ℂ (vacuum I) (xs.prod (vacuum I)) = 0) := by
  induction h with
  | nil b =>
    simp only [List.prod_nil, ContinuousLinearMap.one_apply, ne_eq, not_true_eq_false,
      false_implies, implies_true, and_true]
    exact fun _ => annihilation_singleton (1 : I)
  | @head T hT xs hxs ih =>
    by_cases hx : xs = []
    · subst xs
      simp only [List.prod_cons, List.prod_nil, mul_one, Bool.true_eq_false, false_implies,
        true_and, List.cons_ne_nil, ne_eq, not_false_eq_true, forall_const]
      exact ⟨annihilation_head_vacuum T, (head_vacuum_inner T).trans hT⟩
    · obtain ⟨η, hη⟩ := ih.2.1 rfl hx
      exact ⟨fun _ =>
        (congrArg (fun ξ => star (creation I) (headAmplification T ξ)) hη).trans
          (centered_head_creation_kernel T hT η), by simp, fun _ =>
        (congrArg (fun ξ => inner ℂ (vacuum I) (headAmplification T ξ)) hη).trans
          (head_creation_vacuum_inner T η)⟩
  | @wick n xs hxs ih =>
    obtain ⟨η, hη⟩ := positive_wick_kernel_range (xs.prod (vacuum I)) (ih.1 rfl) n
    exact ⟨by simp, fun _ _ => ⟨η, hη⟩, fun _ =>
      (congrArg (inner ℂ (vacuum I)) hη).trans (creation_vacuum_inner η)⟩

theorem centeredHeadWickWord_trace_zero {b : Bool}
    {xs : List (ListHilbert I →L[ℂ] ListHilbert I)}
    (h : CenteredHeadWickWord b xs) (hne : xs ≠ []) : vacuumFunctional xs.prod = 0 :=
  (centeredHeadWickWord_vector h).2.2 hne

noncomputable def headWickBasisSet (I : Type*) [One I] (b : Bool) :
    Set (ListHilbert I →L[ℂ] ListHilbert I) :=
  if b then {x | ∃ T, pointedHeadState I T = 0 ∧ x = headAmplification T}
  else Set.range (fun n : ℕ => wickOperator I (n + 1))

noncomputable def headWickSets (I : Type*) [One I] :
    Bool → ℕ → List (Set (ListHilbert I →L[ℂ] ListHilbert I))
  | _, 0 => []
  | b, n + 1 => headWickBasisSet I b :: headWickSets I (!b) n

theorem headWickSets_length (I : Type*) [One I] (b : Bool) (n : ℕ) :
    (headWickSets I b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [headWickSets, List.length_cons, ih]

theorem headWickSets_word (b : Bool) (n : ℕ)
    (xs : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hx : List.Forall₂ (fun x s => x ∈ s) xs (headWickSets I b n)) :
    CenteredHeadWickWord b xs := by
  induction n generalizing b xs with
  | zero => cases hx; exact .nil b
  | succ n ih =>
    rcases List.forall₂_cons_right_iff.mp hx with ⟨x, ys, hmem, hys, rfl⟩
    cases b with
    | false =>
      obtain ⟨k, rfl⟩ := hmem
      exact .wick k (ih true ys hys)
    | true =>
      obtain ⟨T, hT, rfl⟩ := hmem
      exact .head T hT (ih false ys hys)

theorem headWickSets_trace_zero (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (xs : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hx : List.Forall₂ (fun x s => x ∈ s) xs (headWickSets I b n)) :
    vacuumFunctional xs.prod = 0 := by
  refine centeredHeadWickWord_trace_zero (headWickSets_word b n xs hx) ?_
  intro he
  have hlen := hx.length_eq
  exact hn (by simpa only [he, List.length_nil, headWickSets_length, eq_comm] using hlen)

theorem headWickSpans_trace_zero (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (xs : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hx : List.Forall₂ (fun x s => x ∈ Submodule.span ℂ s) xs (headWickSets I b n)) :
    vacuumFunctional xs.prod = 0 :=
  product_vanishing_on_spans (vacuumFunctionalCLM I).toLinearMap (headWickSets I b n)
    (headWickSets_trace_zero b n hn) xs hx

noncomputable def headCenteredPolynomialSet (I : Type*) [One I] (b : Bool) :
    Set (ListHilbert I →L[ℂ] ListHilbert I) :=
  if b then headWickBasisSet I true
  else {x | ∃ p : Polynomial ℂ,
    x = Polynomial.aeval (semicircularOperator I) p ∧ vacuumFunctional x = 0}

theorem headCenteredPolynomialSet_subset_span (I : Type*) [One I] (b : Bool) :
    headCenteredPolynomialSet I b ⊆ Submodule.span ℂ (headWickBasisSet I b) := by
  intro x hx
  cases b with
  | true => exact Submodule.subset_span hx
  | false =>
    obtain ⟨p, rfl, hp⟩ := hx
    exact centered_polynomial_mem_wickSpan p hp

noncomputable def headCenteredPolynomialSets (I : Type*) [One I] :
    Bool → ℕ → List (Set (ListHilbert I →L[ℂ] ListHilbert I))
  | _, 0 => []
  | b, n + 1 => headCenteredPolynomialSet I b :: headCenteredPolynomialSets I (!b) n

theorem headCenteredPolynomialSets_mem_spans (b : Bool) (n : ℕ)
    (xs : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hx : List.Forall₂ (fun x s => x ∈ s) xs (headCenteredPolynomialSets I b n)) :
    List.Forall₂ (fun x s => x ∈ Submodule.span ℂ s) xs (headWickSets I b n) := by
  induction n generalizing b xs with
  | zero => cases hx; exact .nil
  | succ n ih =>
    rcases List.forall₂_cons_right_iff.mp hx with ⟨x, ys, hmem, hys, rfl⟩
    exact .cons (headCenteredPolynomialSet_subset_span I b hmem) (ih (!b) ys hys)

theorem headCenteredPolynomials_trace_zero (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (xs : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hx : List.Forall₂ (fun x s => x ∈ s) xs (headCenteredPolynomialSets I b n)) :
    vacuumFunctional xs.prod = 0 :=
  headWickSpans_trace_zero b n hn xs (headCenteredPolynomialSets_mem_spans b n xs hx)

end CStarAbsorption
