import CStarAbsorption.GeneralHeadWickWords
import CStarAbsorption.FreeMomentUniqueness

/-! Norm-closure freeness for general head coefficients and the semicircular factor. -/
namespace CStarAbsorption
open Complementation

noncomputable def headPolynomialFactor (I : Type*) [One I] (b : Bool) :
    Subalgebra ℂ (ListHilbert I →L[ℂ] ListHilbert I) :=
  if b then (headAmplificationHom I).toAlgHom.range
  else (Polynomial.aeval (semicircularOperator I)).range

theorem headCenteredPolynomialSet_eq (I : Type*) [One I] (b : Bool) :
    headCenteredPolynomialSet I b =
      {x | x ∈ headPolynomialFactor I b ∧ vacuumFunctional x = 0} := by
  ext x
  cases b with
  | false =>
    constructor
    · rintro ⟨p, rfl, hp⟩
      exact ⟨⟨p, rfl⟩, hp⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, rfl, hp⟩
  | true =>
    constructor
    · rintro ⟨T, hT, rfl⟩
      exact ⟨⟨T, rfl⟩, (head_vacuum_inner T).trans hT⟩
    · rintro ⟨⟨T, rfl⟩, hT⟩
      exact ⟨T, (head_vacuum_inner T).symm.trans hT, rfl⟩

theorem headCentered_factor_mem_closure {I : Type*} [One I] (b : Bool)
    (x : ListHilbert I →L[ℂ] ListHilbert I)
    (hx : x ∈ closure (headPolynomialFactor I b : Set _)) (hfx : vacuumFunctional x = 0) :
    x ∈ closure (headCenteredPolynomialSet I b) := by
  rw [headCenteredPolynomialSet_eq]
  exact centered_mem_closure (vacuumFunctionalCLM I) (vacuumFunctional_one I)
    (headPolynomialFactor I b) x hx hfx

noncomputable def headCenteredClosedFactorSet (I : Type*) [One I] (b : Bool) :
    Set (ListHilbert I →L[ℂ] ListHilbert I) :=
  {x | x ∈ closure (headPolynomialFactor I b : Set _) ∧ vacuumFunctional x = 0}

noncomputable def headAlternatingClosedFactorSets (I : Type*) [One I] :
    Bool → ℕ → List (Set (ListHilbert I →L[ℂ] ListHilbert I))
  | _, 0 => []
  | b, n + 1 => headCenteredClosedFactorSet I b :: headAlternatingClosedFactorSets I (!b) n

theorem headAlternatingClosed_mem_closures {I : Type*} [One I] (b : Bool) (n : ℕ)
    (ys : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (headAlternatingClosedFactorSets I b n)) :
    List.Forall₂ (fun y s => y ∈ closure s) ys (headCenteredPolynomialSets I b n) := by
  induction n generalizing b ys with
  | zero =>
    cases hy
    exact List.Forall₂.nil
  | succ n ih =>
    rcases List.forall₂_cons_right_iff.mp hy with ⟨y, tail, hmem, ht, rfl⟩
    exact List.Forall₂.cons (headCentered_factor_mem_closure b y hmem.1 hmem.2)
      (ih (!b) tail ht)

/-- Alternating centered elements of the two norm-closed polynomial factors have zero trace. -/
theorem headAlternatingClosed_trace_zero {I : Type*} [One I]
    (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (ys : List (ListHilbert I →L[ℂ] ListHilbert I))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (headAlternatingClosedFactorSets I b n)) :
    vacuumFunctional ys.prod = 0 :=
  product_vanishing_on_closures (vacuumFunctionalCLM I) (vacuumFunctionalCLM I).continuous
    (headCenteredPolynomialSets I b n) (headCenteredPolynomials_trace_zero b n hn)
    ys (headAlternatingClosed_mem_closures b n ys hy)


theorem headClosedFactor_alternatingSets (I : Type*) [One I] (b : Bool) (n : ℕ) :
    alternatingCenteredSets (fun b => (headPolynomialFactor I b).topologicalClosure)
      (vacuumFunctionalCLM I).toLinearMap b n = headAlternatingClosedFactorSets I b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simpa only [alternatingCenteredSets, headAlternatingClosedFactorSets] using
      congrArg (List.cons (headCenteredClosedFactorSet I b)) (ih (!b))

theorem general_head_factors_free (I : Type*) [One I] :
    FreeFactorFamily (fun b => (headPolynomialFactor I b).topologicalClosure)
      (vacuumFunctionalCLM I).toLinearMap := by
  apply freeFactorFamily_of_alternating
  intro b n hn ys hys
  rw [headClosedFactor_alternatingSets] at hys
  exact headAlternatingClosed_trace_zero b n hn ys hys

theorem head_semicircular_factor_closure (I : Type*) [One I] :
    closure (headPolynomialFactor I false : Set _) =
      ((StarAlgebra.adjoin ℂ {semicircularOperator I}).topologicalClosure :
        Set (ListHilbert I →L[ℂ] ListHilbert I)) := by
  have he : headPolynomialFactor I false =
      (StarAlgebra.adjoin ℂ {semicircularOperator I}).toSubalgebra := by
    rw [StarAlgebra.adjoin_toSubalgebra]
    simp only [Set.star_singleton, semicircularOperator_selfadjoint, Set.union_self]
    exact (Algebra.adjoin_singleton_eq_range_aeval ℂ (semicircularOperator I)).symm
  rw [he]
  rfl

end CStarAbsorption
