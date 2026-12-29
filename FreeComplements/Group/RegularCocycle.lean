import Complementation.Operator.RegularAction
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Equiv.TypeTags

namespace FreeComplements
open Complementation
variable {G : Type*} [Group G]

noncomputable def regularMultiplicativeAction :
    G →* MulAut (Multiplicative (GroupHilbert G)) where
  toFun g := (leftRegular g).toLinearEquiv.toAddEquiv.toMultiplicative
  map_one' := by
    apply DFunLike.ext
    intro ξ
    exact leftRegular_one ξ
  map_mul' g h := by
    apply DFunLike.ext
    intro ξ
    exact leftRegular_mul g h ξ

variable {I : Type*}
noncomputable def regularCocycleLift (k : I → GroupHilbert (FreeGroup I)) :
    FreeGroup I →* SemidirectProduct (Multiplicative (GroupHilbert (FreeGroup I)))
      (FreeGroup I) regularMultiplicativeAction :=
  FreeGroup.lift (fun i => ⟨Multiplicative.ofAdd (k i), FreeGroup.of i⟩)

theorem regularCocycleLift_right (k : I → GroupHilbert (FreeGroup I)) (g : FreeGroup I) :
    (regularCocycleLift k g).right = g := by
  have h := FreeGroup.lift_unique
    (SemidirectProduct.rightHom.comp (regularCocycleLift k))
    (f := FreeGroup.of) (by intro i; simp [regularCocycleLift, SemidirectProduct.rightHom])
    (x := g)
  simpa only [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right,
    FreeGroup.lift_of_apply] using h
def IsRegularCocycle (c : G → GroupHilbert G) : Prop :=
  ∀ g h, c (g * h) = c g + leftRegular g (c h)

noncomputable def regularCocycle (k : I → GroupHilbert (FreeGroup I))
    (g : FreeGroup I) : GroupHilbert (FreeGroup I) :=
  Multiplicative.toAdd (regularCocycleLift k g).left

theorem regularCocycle_of (k : I → GroupHilbert (FreeGroup I)) (i : I) :
    regularCocycle k (FreeGroup.of i) = k i := by
  simp [regularCocycle, regularCocycleLift]

theorem regularCocycle_isCocycle (k : I → GroupHilbert (FreeGroup I)) :
    IsRegularCocycle (regularCocycle k) := by
  intro g h
  have he := congrArg (fun z => Multiplicative.toAdd z.left)
    ((regularCocycleLift k).map_mul g h)
  change regularCocycle k (g * h) = regularCocycle k g +
    leftRegular (regularCocycleLift k g).right (regularCocycle k h) at he
  simpa only [regularCocycleLift_right] using he
theorem regularCocycle_one {c : G → GroupHilbert G} (hc : IsRegularCocycle c) : c 1 = 0 := by
  have h : c 1 + 0 = c 1 + c 1 := by simpa only [one_mul, leftRegular_one, add_zero] using hc 1 1
  exact (add_left_cancel h).symm

theorem regularCocycle_inv {c : G → GroupHilbert G} (hc : IsRegularCocycle c) (g : G) :
    c g⁻¹ = -leftRegular g⁻¹ (c g) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [inv_mul_cancel, regularCocycle_one hc] using (hc g⁻¹ g).symm
theorem regularCocycle_unique (k : I → GroupHilbert (FreeGroup I))
    {c : FreeGroup I → GroupHilbert (FreeGroup I)} (hc : IsRegularCocycle c)
    (hk : ∀ i, c (FreeGroup.of i) = k i) (g : FreeGroup I) :
    c g = regularCocycle k g := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [regularCocycle_one hc, regularCocycle_one (regularCocycle_isCocycle k)]
  | of i => exact (hk i).trans (regularCocycle_of k i).symm
  | inv_of i ih => rw [regularCocycle_inv hc, regularCocycle_inv (regularCocycle_isCocycle k), ih]
  | mul g h ihg ihh => rw [hc, regularCocycle_isCocycle k, ihg, ihh]

theorem regularCocycle_pow {c : G → GroupHilbert G} (hc : IsRegularCocycle c)
    (g : G) (n : ℕ) : c (g ^ n) = ∑ j ∈ Finset.range n, leftRegular (g ^ j) (c g) := by
  induction n with
  | zero => simp [regularCocycle_one hc]
  | succ n ih => rw [pow_succ, hc, ih, Finset.sum_range_succ]
theorem regularCocycle_real (k : I → GroupHilbert (FreeGroup I))
    (hk : ∀ i x, (k i x).im = 0) (g : FreeGroup I) :
    ∀ x, (regularCocycle k g x).im = 0 := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro x
    rw [regularCocycle_one (regularCocycle_isCocycle k)]
    rfl
  | of i => intro x; simpa only [regularCocycle_of] using hk i x
  | inv_of i ih =>
    intro x
    rw [regularCocycle_inv (regularCocycle_isCocycle k)]
    change (-(regularCocycle k (FreeGroup.of i) (((FreeGroup.of i)⁻¹)⁻¹ * x))).im = 0
    simp only [Complex.neg_im, ih, neg_zero]
  | mul g h ihg ihh =>
    intro x
    rw [regularCocycle_isCocycle k g h]
    change (regularCocycle k g x + regularCocycle k h (g⁻¹ * x)).im = 0
    simp only [Complex.add_im, ihg, ihh, add_zero]
end FreeComplements
