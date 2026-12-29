import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Star.StarAlgHom

/-!
# The squared trace distance to a subalgebra

The conditional expectation attains the infimum. The argument works even when
the trace is not faithful. Invariance of the distance uses only invariance of
the trace and subalgebra, so no equivariance of the expectation is required.
-/

namespace Microstates.TraceDistance

variable {A : Type*} [CStarAlgebra A]

noncomputable def square (τ : A →ₗ[ℂ] ℂ) (x : A) : ℝ := (τ (star x * x)).re

noncomputable def distanceSq (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) (x : A) : ℝ :=
  ⨅ d : D, square τ (x - d.val)

/-- The expectation identities used to make the two mixed terms vanish. -/
structure IsExpectation (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) (E : A → A) : Prop where
  mem : ∀ x, E x ∈ D
  preserves : ∀ x, τ (E x) = τ x
  star_eq : ∀ x, E (star x) = star (E x)
  mul_left : ∀ d ∈ D, ∀ x, E (d * x) = d * E x
  mul_right : ∀ d ∈ D, ∀ x, E (x * d) = E x * d

variable {τ : A →ₗ[ℂ] ℂ} {D : StarSubalgebra ℂ A} {E : A → A}

theorem square_unitary (h1 : τ 1 = 1) {x : A} (hx : x ∈ unitary A) : square τ x = 1 := by
  rw [square, (Unitary.mem_iff.mp hx).1, h1, Complex.one_re]

theorem square_star (ht : ∀ x y, τ (x * y) = τ (y * x)) (x : A) :
    square τ (star x) = square τ x := by
  rw [square, star_star, ht, square]

theorem orthogonal_left (hE : IsExpectation τ D E) (x : A) {d : A} (hd : d ∈ D) :
    τ (star (x - E x) * d) = 0 := by
  rw [star_sub, sub_mul, map_sub, ← hE.preserves (star x * d), hE.mul_right d hd, hE.star_eq,
    sub_self]

theorem orthogonal_right (hE : IsExpectation τ D E) (x : A) {d : A} (hd : d ∈ D) :
    τ (star d * (x - E x)) = 0 := by
  rw [mul_sub, map_sub, ← hE.preserves (star d * x), hE.mul_left _ (star_mem hd), sub_self]

/-- The exact excess over the best squared error. -/
theorem pythagorean (hE : IsExpectation τ D E) (x : A) {d : A} (hd : d ∈ D) :
    square τ (x - d) = square τ (x - E x) + square τ (E x - d) := by
  have h : E x - d ∈ D := sub_mem (hE.mem x) hd
  have he : x - d = (x - E x) + (E x - d) := (sub_add_sub_cancel _ _ _).symm
  rw [he, square, star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add,
    orthogonal_left hE x h, orthogonal_right hE x h, add_zero, zero_add, Complex.add_re]
  rfl

theorem decomposition (hE : IsExpectation τ D E) (x : A) :
    square τ x = square τ (x - E x) + square τ (E x) := by
  simpa only [sub_zero] using pythagorean hE x D.zero_mem

theorem best (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x) (x : A)
    {d : A} (hd : d ∈ D) : square τ (x - E x) ≤ square τ (x - d) := by
  rw [pythagorean hE x hd]
  exact le_add_of_nonneg_right (hp _)

/-- The infimum is attained at the conditional expectation. -/
theorem distanceSq_eq (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x) (x : A) :
    distanceSq τ D x = square τ (x - E x) := by
  exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun d : D ↦ best hE hp x d.property) fun _ h ↦ ⟨⟨E x, hE.mem x⟩, h⟩

theorem distanceSq_nonneg (D : StarSubalgebra ℂ A) (hp : ∀ x, 0 ≤ square τ x) (x : A) :
    0 ≤ distanceSq τ D x := le_ciInf fun _ ↦ hp _

/-- Faithfulness is needed only for the converse from zero distance to membership. -/
theorem distanceSq_eq_zero_iff (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x)
    (hf : ∀ x, square τ x = 0 → x = 0) (x : A) : distanceSq τ D x = 0 ↔ x ∈ D := by
  rw [distanceSq_eq hE hp]
  constructor
  · intro h
    exact (sub_eq_zero.mp (hf _ h)).symm ▸ hE.mem x
  · intro hx
    refine le_antisymm ((best hE hp x hx).trans ?_) (hp _)
    simp [square]

theorem distanceSq_sub (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x) (x : A) :
    distanceSq τ D x = square τ x - square τ (E x) := by
  rw [distanceSq_eq hE hp, decomposition hE x, add_sub_cancel_right]

theorem distanceSq_unitary (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x)
    (h1 : τ 1 = 1) {x : A} (hx : x ∈ unitary A) :
    distanceSq τ D x = 1 - square τ (E x) := by
  rw [distanceSq_sub hE hp, square_unitary h1 hx]

/-- Reindexing the approximants by adjoint. -/
theorem distanceSq_star (D : StarSubalgebra ℂ A) (ht : ∀ x y, τ (x * y) = τ (y * x)) (x : A) :
    distanceSq τ D (star x) = distanceSq τ D x := by
  have hs : Function.Surjective (star : D → D) := fun d ↦ ⟨star d, star_star d⟩
  unfold distanceSq
  rw [← hs.iInf_comp (fun d : D ↦ square τ (star x - d.val))]
  apply iInf_congr
  intro d
  change square τ (star x - star d.val) = _
  rw [← star_sub, square_star ht]

theorem square_invariant (α : A ≃⋆ₐ[ℂ] A) (hα : ∀ y, τ (α y) = τ y) (x : A) :
    square τ (α x) = square τ x := by
  rw [square, ← map_star, ← map_mul, hα, square]

/-- The automorphism permutes the approximants and preserves the trace square. -/
theorem distanceSq_invariant (α : A ≃⋆ₐ[ℂ] A) (hα : ∀ y, τ (α y) = τ y)
    (hD : ∀ y, α y ∈ D ↔ y ∈ D) (x : A) : distanceSq τ D (α x) = distanceSq τ D x := by
  let f : D → D := fun d ↦ ⟨α d.val, (hD _).mpr d.property⟩
  have hs : Function.Surjective f := by
    intro d
    obtain ⟨y, hy⟩ := α.surjective d.val
    exact ⟨⟨y, (hD y).mp (hy.symm ▸ d.property)⟩, Subtype.ext hy⟩
  unfold distanceSq
  rw [← hs.iInf_comp (fun d : D ↦ square τ (α x - d.val))]
  apply iInf_congr
  intro d
  change square τ (α x - α d.val) = _
  rw [← map_sub, square_invariant α hα]

theorem expectation_invariant (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x)
    (α : A ≃⋆ₐ[ℂ] A) (hα : ∀ y, τ (α y) = τ y)
    (hD : ∀ y, α y ∈ D ↔ y ∈ D) (x : A) : square τ (E (α x)) = square τ (E x) := by
  have h := distanceSq_invariant α hα hD x
  rw [distanceSq_sub hE hp, distanceSq_sub hE hp, square_invariant α hα] at h
  exact sub_right_inj.mp h

end Microstates.TraceDistance
