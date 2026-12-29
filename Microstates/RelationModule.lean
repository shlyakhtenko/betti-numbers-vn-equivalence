import Microstates.Cocycle
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Rational relation modules and finite cocycle tests, Remark 4.3(1)

For N = ker q the restriction of the free cocycle to N is additive. Its induced
map on the abelianization intertwines conjugation and the G-action. Consequently
a family of relators whose conjugates span the rationalized abelianization tests
descent of the cocycle without having to normally generate N.
-/

namespace Microstates.RelationModule

open Cocycle groupCohomology
open scoped TensorProduct

variable {F G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
  (q : FreeGroup F →* G) (ξ : F → E)

/-- Write the abelianization additively. -/
abbrev Relations := Additive (Abelianization q.ker)

def classOf (n : q.ker) : Relations q := Additive.ofMul (Abelianization.of n)

theorem classOf_surjective : Function.Surjective (classOf q) := by
  intro x
  change ∃ n : q.ker, Abelianization.of n = x.toMul
  exact QuotientGroup.mk_surjective x.toMul

/-- Conjugation of N by a word, passed to the abelianization. -/
def conjugate (w : FreeGroup F) : Relations q →+ Relations q :=
  MonoidHom.toAdditive
    (Abelianization.map (MulAut.conjNormal (H := q.ker) w).toMonoidHom)

theorem conjugate_classOf (w : FreeGroup F) (n : q.ker) :
    conjugate q w (classOf q n) = classOf q (MulAut.conjNormal w n) := rfl

/-- Two lifts of the same group element differ by inner conjugation in N,
which disappears in its abelianization. -/
theorem conjugate_eq_of_eq {w v : FreeGroup F} (h : q w = q v) :
    conjugate q w = conjugate q v := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨n, rfl⟩ := classOf_surjective q x
  let k : q.ker := ⟨w * v⁻¹, by rw [MonoidHom.mem_ker, map_mul, h, map_inv, mul_inv_cancel]⟩
  have he : MulAut.conjNormal w n = k * MulAut.conjNormal v n * k⁻¹ := by
    apply Subtype.ext
    simp [k, MulAut.conjNormal_apply, mul_assoc]
  rw [conjugate_classOf, conjugate_classOf, he]
  simp [classOf]

/-- On the kernel, the twisting element in the cocycle identity acts trivially. -/
def restriction : q.ker →* Multiplicative E where
  toFun n := Multiplicative.ofAdd (fox q ξ n)
  map_one' := by
    change Multiplicative.ofAdd (fox q ξ 1) = 1
    rw [fox_one]
    rfl
  map_mul' n m := by
    change fox q ξ (n.val * m.val) = fox q ξ n + fox q ξ m
    rw [fox_mul, MonoidHom.mem_ker.mp n.property, one_smul]

/-- The additive map induced by the restriction of the free cocycle. -/
def induced : Relations q →+ E :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (restriction q ξ))

theorem induced_classOf (n : q.ker) : induced q ξ (classOf q n) = fox q ξ n := rfl

theorem fox_conjugate (w : FreeGroup F) (n : q.ker) :
    fox q ξ (w * n.val * w⁻¹) = q w • fox q ξ n := by
  rw [fox_mul, fox_mul, map_mul, MonoidHom.mem_ker.mp n.property, mul_one, fox_inv,
    smul_neg, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, add_comm (fox q ξ w),
    add_assoc, add_neg_cancel, add_zero]

theorem induced_equivariant (w : FreeGroup F) (x : Relations q) :
    induced q ξ (conjugate q w x) = q w • induced q ξ x := by
  obtain ⟨n, rfl⟩ := classOf_surjective q x
  rw [conjugate_classOf, induced_classOf, induced_classOf, MulAut.conjNormal_apply]
  exact fox_conjugate q ξ w n

/-- The rationalization with scalars written on the left. -/
abbrev RationalRelations := ℚ ⊗[ℤ] Relations q

noncomputable def imageOf (n : q.ker) : RationalRelations q := (1 : ℚ) ⊗ₜ[ℤ] classOf q n

noncomputable def rationalConjugate (w : FreeGroup F) :
    RationalRelations q →ₗ[ℚ] RationalRelations q :=
  (conjugate q w).toIntLinearMap.baseChange ℚ

theorem rationalConjugate_imageOf (w : FreeGroup F) (n : q.ker) :
    rationalConjugate q w (imageOf q n) = imageOf q (MulAut.conjNormal w n) := by
  rw [rationalConjugate, imageOf, LinearMap.baseChange_tmul]
  rfl

/-- A direct description of the rational span of the translates, indexed by lifts
of group elements in the free group. -/
def Generates (s : Set q.ker) : Prop :=
  Submodule.span ℚ (Set.range (fun p : FreeGroup F × s =>
    imageOf q (MulAut.conjNormal p.1 p.2.val))) = ⊤

variable [Module ℚ E]

noncomputable def rationalInduced : RationalRelations q →ₗ[ℚ] E :=
  (induced q ξ).toIntLinearMap.liftBaseChange ℚ

theorem rationalInduced_imageOf (n : q.ker) :
    rationalInduced q ξ (imageOf q n) = fox q ξ n := by
  rw [rationalInduced, imageOf, LinearMap.liftBaseChange_one_tmul]
  rfl

theorem rationalInduced_equivariant (w : FreeGroup F) (x : RationalRelations q) :
    rationalInduced q ξ (rationalConjugate q w x) = q w • rationalInduced q ξ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  | tmul a y =>
    rw [rationalConjugate, LinearMap.baseChange_tmul, rationalInduced,
      LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
    change a • induced q ξ (conjugate q w y) = q w • a • induced q ξ y
    rw [induced_equivariant, smul_comm]

theorem rationalInduced_eq_zero {s : Set q.ker} (hs : Generates q s)
    (hz : ∀ n ∈ s, fox q ξ n = 0) : rationalInduced q ξ = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  unfold Generates at hs
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w, n⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, rationalInduced_imageOf, MulAut.conjNormal_apply,
    fox_conjugate, hz n.val n.property, smul_zero]

theorem kills_kernel {s : Set q.ker} (hs : Generates q s)
    (hz : ∀ n ∈ s, fox q ξ n = 0) (n : q.ker) : fox q ξ n = 0 := by
  rw [← rationalInduced_imageOf, rationalInduced_eq_zero q ξ hs hz]
  rfl

/-- Finite relator test for existence and uniqueness of an extension to G. -/
theorem finite_test (hq : Function.Surjective q) (s : Finset q.ker)
    (hs : Generates q (s : Set q.ker)) :
    (∃! b : G → E, IsCocycle₁ b ∧ ∀ i, b (q (FreeGroup.of i)) = ξ i) ↔
      ∀ n ∈ s, fox q ξ n = 0 := by
  rw [Cocycle.extends_iff q ξ hq (q.ker : Set (FreeGroup F))
    (Subgroup.normalClosure_eq_self q.ker).symm]
  exact ⟨fun h n _ => h n n.property, fun h w hw => kills_kernel q ξ hs h ⟨w, hw⟩⟩

/-- The Jacobian for the chosen relators has exactly the restrictions of cocycles
as its kernel, as in (2.2). -/
theorem finite_jacobian (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 E] [SMulCommClass G 𝕜 E]
    (hq : Function.Surjective q) (s : Finset q.ker) (hs : Generates q (s : Set q.ker)) :
    ξ ∈ LinearMap.ker (jacobian q 𝕜 (q.ker.subtype '' (s : Set q.ker))) ↔
      ∃! b : G → E, IsCocycle₁ b ∧ ∀ i, b (q (FreeGroup.of i)) = ξ i := by
  rw [LinearMap.mem_ker, finite_test q ξ hq s hs]
  constructor
  · intro h n hn
    exact congrFun h ⟨n, n, hn, rfl⟩
  · intro h
    funext w
    obtain ⟨n, hn, he⟩ := w.property
    change fox q ξ w.val = 0
    rw [← he]
    exact h n hn

end Microstates.RelationModule
