import Microstates.JetLinear

/-! Centered word reduction, retaining the cuts of the original polynomial. -/
namespace Microstates.JetNormal
open CutJet JetLinear
noncomputable section
variable {A : Type} [CStarAlgebra A]
    (τ : A →ₗ[ℂ] ℂ) (R : Bool → A → Cuts A → Prop)

structure Closed : Prop where
  unit : τ 1 = 1
  bi : ∀ ⦃i x d⦄, R i x d → Bi d
  center : ∀ ⦃i x d⦄, R i x d → R i (x - τ x • (1 : A)) d
  mul : ∀ ⦃i x y d e⦄, R i x d → R i y e → R i (x*y) (prod x y d e)

inductive Red : Bool → A → Cuts A → Prop
  | single {i x d} : R i x d → τ x = 0 → Red i x d
  | cons {i j x y d e} : R i x d → τ x = 0 → i ≠ j → Red j y e →
      Red i (x*y) (prod x y d e)

inductive Span : A → Cuts A → Prop
  | unit : Span 1 0
  | word {i x d} : Red τ R i x d → Span x d
  | add {x y d e} : Span x d → Span y e → Span (x+y) (d+e)
  | scale (c : ℂ) {x d} : Span x d → Span (c • x) (c • d)

variable {τ R} {x y : A} {d e : Cuts A} {i j : Bool}

theorem bi (h : Closed τ R) (w : Span τ R x d) : Bi d := by
  induction w with
  | unit => exact JetLinear.zero
  | word w =>
    induction w with
    | single a _ => exact h.bi a
    | cons a _ _ _ ih => exact (h.bi a).product ih _ _
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c

theorem single (h : Closed τ R) (a : R i x d) : Span τ R x d := by
  have z : τ (x - τ x • (1 : A)) = 0 := by simp [h.unit]
  simpa using Span.add (Span.word (Red.single (h.center a) z)) (Span.scale (τ x) .unit)

theorem distinct (h : Closed τ R) (a : R i x d) (w : Red τ R j y e) (ne : i ≠ j) :
    Span τ R (x*y) (prod x y d e) := by
  have z : τ (x - τ x • (1 : A)) = 0 := by simp [h.unit]
  have l := Span.add (Span.word (Red.cons (h.center a) z ne w)) (Span.scale (τ x) (.word w))
  have he : prod (x - τ x • (1 : A)) y d e + τ x • e = prod x y d e := by
    have u := bi h (.word w)
    funext n b c
    have t := u.addL n (b * (x - τ x • (1 : A))) (τ x • b) c
    rw [u.scaleL, mul_sub, mul_smul_comm, mul_one, sub_add_cancel] at t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, prod, add_assoc, mul_sub, mul_smul_comm, mul_one, ← t]
  rw [he, sub_mul, smul_mul_assoc, one_mul, sub_add_cancel] at l
  exact l

theorem prepend (h : Closed τ R) (a : R i x d) (w : Red τ R j y e) :
    Span τ R (x*y) (prod x y d e) := by
  by_cases eq : i = j
  · subst j
    cases w with
    | single b _ => exact single h (h.mul a b)
    | cons b _ ne tail =>
      rw [← mul_assoc, ← JetLinear.assoc]
      exact distinct h (h.mul a b) tail ne
  · exact distinct h a w eq

end
end Microstates.JetNormal
