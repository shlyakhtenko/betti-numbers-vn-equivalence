import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Positivity in bounded products and closed star subalgebras

A bounded family of positive operators has a bounded family of square roots.
Thus the order used to test a universal inequality in all coordinates makes
the product a star-ordered ring. Closed unital star subalgebras inherit this
order because continuous functional calculus preserves membership.
-/

namespace Microstates.ProductOrder

open scoped ENNReal

noncomputable section

section Product

variable {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)]

/-- The bounded product of unital C⋆-algebras. -/
scoped instance cstarProduct [∀ i, Nontrivial (A i)] : CStarAlgebra (lp A ∞) where

/-- Evaluation on a single coordinate is a unital star homomorphism. -/
def eval [∀ i, Nontrivial (A i)] (i : I) : lp A ∞ →⋆ₐ[ℂ] A i where
  toFun x := x i
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_star' _ := rfl
  commutes' _ := rfl

@[simp] theorem eval_apply [∀ i, Nontrivial (A i)] (i : I) (x : lp A ∞) :
    eval i x = x i := rfl

variable [∀ i, PartialOrder (A i)]

scoped instance productOrder : PartialOrder (lp A ∞) :=
  PartialOrder.lift (fun x : lp A ∞ => (⇑x : ∀ i, A i)) (fun _ _ h => lp.ext h)

theorem le_iff {x y : lp A ∞} : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

theorem nonneg_iff {x : lp A ∞} : 0 ≤ x ↔ ∀ i, 0 ≤ x i := Iff.rfl

variable [∀ i, StarOrderedRing (A i)]

theorem sqrt_mem {x : lp A ∞} (hx : 0 ≤ x) :
    Memℓp (fun i => CFC.sqrt (x i)) ∞ := by
  refine memℓp_infty ⟨Real.sqrt ‖x‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  change ‖CFC.sqrt (x i)‖ ≤ Real.sqrt ‖x‖
  rw [CFC.norm_sqrt (x i) (nonneg_iff.mp hx i)]
  exact Real.sqrt_le_sqrt (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)

scoped instance starOrderedProduct : StarOrderedRing (lp A ∞) := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z i
    exact add_le_add_right (le_iff.mp h i) (z i)
  intro x
  constructor
  · intro hx
    refine ⟨⟨fun i => CFC.sqrt (x i), sqrt_mem hx⟩, lp.ext (funext fun i => ?_)⟩
    change x i = star (CFC.sqrt (x i)) * CFC.sqrt (x i)
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ (nonneg_iff.mp hx i)]
  · rintro ⟨s, rfl⟩
    exact fun i => star_mul_self_nonneg (s i)

end Product

section Closed

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (S : StarSubalgebra ℂ B) [IsClosed (S : Set B)]

theorem sqrt_mem_closed {x : B} (hx : 0 ≤ x) (h : x ∈ S) : CFC.sqrt x ∈ S := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hx]
  exact cfc_mem (𝕜' := ℂ) _ h

/-- A closed unital star subalgebra gets its C⋆-algebra structure from
`StarSubalgebra.cstarAlgebra`. Its inherited partial order is a star order. -/
scoped instance starOrderedClosed : StarOrderedRing S := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    exact add_le_add_right (show (x : B) ≤ (y : B) from h) (z : B)
  intro x
  constructor
  · intro hx
    have hp : 0 ≤ (x : B) := hx
    refine ⟨⟨CFC.sqrt (x : B), sqrt_mem_closed S hp x.property⟩, Subtype.ext ?_⟩
    change (x : B) = star (CFC.sqrt (x : B)) * CFC.sqrt (x : B)
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hp]
  · rintro ⟨s, rfl⟩
    exact star_mul_self_nonneg (s : B)

end Closed

section Subalgebra

variable {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]
  [∀ i, PartialOrder (A i)]
  {S : StarSubalgebra ℂ (lp A ∞)}

theorem subalgebra_le_iff {x y : S} : x ≤ y ↔ ∀ i, (x : lp A ∞) i ≤ (y : lp A ∞) i :=
  Iff.rfl

theorem subalgebra_nonneg_iff {x : S} : 0 ≤ x ↔ ∀ i, 0 ≤ (x : lp A ∞) i := Iff.rfl

variable [∀ i, StarOrderedRing (A i)] [IsClosed (S : Set (lp A ∞))]

/-- Coordinatewise positivity gives a single star square in the closed subalgebra. -/
theorem subalgebra_square_iff {x : S} :
    (∀ i, 0 ≤ (x : lp A ∞) i) ↔ ∃ y : S, x = star y * y := by
  rw [← subalgebra_nonneg_iff]
  constructor
  · intro hx
    refine ⟨CFC.sqrt x, ?_⟩
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hx]
  · rintro ⟨y, rfl⟩
    exact star_mul_self_nonneg y

end Subalgebra

end

end Microstates.ProductOrder
