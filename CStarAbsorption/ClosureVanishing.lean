import CStarAbsorption.PolynomialFreeness
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # Continuous extension of ordered-product vanishing -/

namespace CStarAbsorption

theorem product_vanishing_on_closures {A : Type*} [Monoid A] [TopologicalSpace A]
    [ContinuousMul A] (f : A → ℂ) (hf : Continuous f) (sets : List (Set A))
    (hb : ∀ ys : List A, List.Forall₂ (fun y s => y ∈ s) ys sets → f ys.prod = 0)
    (xs : List A) (hx : List.Forall₂ (fun x s => x ∈ closure s) xs sets) :
    f xs.prod = 0 := by
  induction hx generalizing f with
  | nil => exact hb [] List.Forall₂.nil
  | @cons x s xs sets hx hxs ih =>
    change f (x * xs.prod) = 0
    apply closure_minimal (s := s) (t := {a | f (a * xs.prod) = 0}) ?_ ?_ hx
    · intro a ha
      exact ih (fun z => f (a * z)) (hf.comp (continuous_const.mul continuous_id))
        (fun ys hy => hb (a :: ys) (List.Forall₂.cons ha hy))
    · exact isClosed_eq (hf.comp (continuous_id.mul continuous_const)) continuous_const

theorem centered_mem_closure {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (f : A →L[ℂ] ℂ) (hf : f 1 = 1) (s : Subalgebra ℂ A) (x : A)
    (hx : x ∈ closure (s : Set A)) (hfx : f x = 0) :
    x ∈ closure {y : A | y ∈ s ∧ f y = 0} := by
  let c : A → A := fun y => y - f y • 1
  have hc : Continuous c := continuous_id.sub (f.continuous.smul continuous_const)
  have hcx : c x = x := by simp [c, hfx]
  have hm : Set.MapsTo c (s : Set A) {y : A | y ∈ s ∧ f y = 0} := by
    intro y hy
    refine ⟨s.sub_mem hy (s.smul_mem s.one_mem (f y)), ?_⟩
    simp [c, map_sub, map_smul, hf]
  rw [← hcx]
  exact hm.closure hc hx

noncomputable def polynomialFactor (G : Type*) [Group G] (b : Bool) :
    Subalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G) :=
  if b then (listPolynomial G).range
  else (Polynomial.aeval (semicircularOperator G)).range

theorem centeredPolynomialSet_eq (G : Type*) [Group G] (b : Bool) :
    centeredPolynomialSet G b =
      {x | x ∈ polynomialFactor G b ∧ vacuumFunctional x = 0} := by
  ext x
  cases b <;> simp only [centeredPolynomialSet, polynomialFactor, Bool.false_eq_true,
    ↓reduceIte, Set.mem_setOf_eq, AlgHom.mem_range]
  · constructor
    · rintro ⟨p, rfl, hp⟩
      exact ⟨⟨p, rfl⟩, hp⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, rfl, hp⟩
  · constructor
    · rintro ⟨p, rfl, hp⟩
      exact ⟨⟨p, rfl⟩, hp⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, rfl, hp⟩

theorem centered_factor_mem_closure {G : Type*} [Group G] (b : Bool)
    (x : ListHilbert G →L[ℂ] ListHilbert G)
    (hx : x ∈ closure (polynomialFactor G b : Set _)) (hfx : vacuumFunctional x = 0) :
    x ∈ closure (centeredPolynomialSet G b) := by
  rw [centeredPolynomialSet_eq]
  exact centered_mem_closure (vacuumFunctionalCLM G) (vacuumFunctional_one G)
    (polynomialFactor G b) x hx hfx

noncomputable def centeredClosedFactorSet (G : Type*) [Group G] (b : Bool) :
    Set (ListHilbert G →L[ℂ] ListHilbert G) :=
  {x | x ∈ closure (polynomialFactor G b : Set _) ∧ vacuumFunctional x = 0}

noncomputable def alternatingClosedFactorSets (G : Type*) [Group G] :
    Bool → ℕ → List (Set (ListHilbert G →L[ℂ] ListHilbert G))
  | _, 0 => []
  | b, n + 1 => centeredClosedFactorSet G b :: alternatingClosedFactorSets G (!b) n

theorem alternating_closed_mem_closures {G : Type*} [Group G] (b : Bool) (n : ℕ)
    (ys : List (ListHilbert G →L[ℂ] ListHilbert G))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (alternatingClosedFactorSets G b n)) :
    List.Forall₂ (fun y s => y ∈ closure s) ys (alternatingPolynomialSets G b n) := by
  induction n generalizing b ys with
  | zero =>
    cases hy
    exact List.Forall₂.nil
  | succ n ih =>
    rcases List.forall₂_cons_right_iff.mp hy with ⟨y, tail, hmem, ht, rfl⟩
    exact List.Forall₂.cons (centered_factor_mem_closure b y hmem.1 hmem.2)
      (ih (!b) tail ht)

/-- Alternating centered elements of the two norm-closed polynomial factors have zero trace. -/
theorem alternating_centered_closed_factors_trace_zero {G : Type*} [Group G]
    (b : Bool) (n : ℕ) (hn : n ≠ 0)
    (ys : List (ListHilbert G →L[ℂ] ListHilbert G))
    (hy : List.Forall₂ (fun y s => y ∈ s) ys (alternatingClosedFactorSets G b n)) :
    vacuumFunctional ys.prod = 0 :=
  product_vanishing_on_closures (vacuumFunctionalCLM G) (vacuumFunctionalCLM G).continuous
    (alternatingPolynomialSets G b n) (alternating_centered_polynomials_trace_zero b n hn)
    ys (alternating_closed_mem_closures b n ys hy)

theorem reducedInclusion_mem_factor_closure {G : Type*} [Group G]
    (x : reducedGroupAlgebra G) :
    reducedInclusionCLM G x ∈ closure (polynomialFactor G true : Set _) := by
  refine (regularPolynomialInto_dense G).induction_on x ?_ ?_
  · exact isClosed_closure.preimage (reducedInclusionCLM G).continuous
  · intro p
    rw [reducedInclusionCLM_polynomial]
    exact subset_closure ((listPolynomial G).mem_range_self p)

/-- The completed group factor is exactly the image of the reduced group C*-algebra. -/
theorem group_factor_closure_eq_range (G : Type*) [Group G] :
    closure (polynomialFactor G true : Set _) = Set.range (reducedInclusionCLM G) := by
  apply Set.Subset.antisymm
  · apply closure_minimal
    · intro y hy
      obtain ⟨p, rfl⟩ := (listPolynomial G).mem_range.mp hy
      exact ⟨regularPolynomialInto G p, reducedInclusionCLM_polynomial p⟩
    · have hi : Isometry (reducedInclusionCLM G) :=
        AddMonoidHomClass.isometry_of_norm (reducedInclusionCLM G) reducedInclusionCLM_norm
      exact hi.isClosedEmbedding.isClosed_range
  · rintro _ ⟨x, rfl⟩
    exact reducedInclusion_mem_factor_closure x

theorem semicircular_polynomialFactor_eq (G : Type*) [Group G] :
    polynomialFactor G false =
      (StarAlgebra.adjoin ℂ {semicircularOperator G}).toSubalgebra := by
  rw [StarAlgebra.adjoin_toSubalgebra]
  simp only [Set.star_singleton, semicircularOperator_selfadjoint, Set.union_self]
  exact (Algebra.adjoin_singleton_eq_range_aeval ℂ (semicircularOperator G)).symm

/-- The other completed factor is the norm-closed star algebra generated by S. -/
theorem semicircular_factor_closure_eq (G : Type*) [Group G] :
    closure (polynomialFactor G false : Set _) =
      ((StarAlgebra.adjoin ℂ {semicircularOperator G}).topologicalClosure :
        Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  rw [semicircular_polynomialFactor_eq]
  rfl

end CStarAbsorption
