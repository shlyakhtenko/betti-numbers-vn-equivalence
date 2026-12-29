import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic

namespace FreeComplements
variable {G : Type*} [Group G]

noncomputable def groupRingMultiplicativeAction :
    G →* MulAut (Multiplicative (MonoidAlgebra ℤ G)) where
  toFun g := ((Units.mulLeftLinearEquiv ℤ (MonoidAlgebra ℤ G))
    ((MonoidAlgebra.of ℤ G).toHomUnits g)).toAddEquiv.toMultiplicative
  map_one' := by
    apply DFunLike.ext
    intro a
    change MonoidAlgebra.of ℤ G 1 * a.toAdd = a.toAdd
    simp only [map_one, one_mul]
  map_mul' g h := by
    apply DFunLike.ext
    intro a
    change MonoidAlgebra.of ℤ G (g * h) * a.toAdd =
      MonoidAlgebra.of ℤ G g * (MonoidAlgebra.of ℤ G h * a.toAdd)
    rw [map_mul, mul_assoc]

variable {I : Type*} [DecidableEq I]
noncomputable def foxLift (j : I) :
    FreeGroup I →* SemidirectProduct (Multiplicative (MonoidAlgebra ℤ (FreeGroup I)))
      (FreeGroup I) groupRingMultiplicativeAction :=
  FreeGroup.lift (fun i => ⟨Multiplicative.ofAdd (if i = j then 1 else 0), FreeGroup.of i⟩)

theorem foxLift_right (j : I) (g : FreeGroup I) : (foxLift j g).right = g := by
  have h := FreeGroup.lift_unique
    (SemidirectProduct.rightHom.comp (foxLift j))
    (f := FreeGroup.of) (by intro i; simp [foxLift, SemidirectProduct.rightHom]) (x := g)
  simpa only [MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right,
    FreeGroup.lift_of_apply] using h

noncomputable def foxDerivative (j : I) (g : FreeGroup I) : MonoidAlgebra ℤ (FreeGroup I) :=
  Multiplicative.toAdd (foxLift j g).left

theorem foxDerivative_of (j i : I) :
    foxDerivative j (FreeGroup.of i) = if i = j then 1 else 0 := by
  simp [foxDerivative, foxLift]

theorem foxDerivative_mul (j : I) (g h : FreeGroup I) :
    foxDerivative j (g * h) = foxDerivative j g +
      MonoidAlgebra.of ℤ (FreeGroup I) g * foxDerivative j h := by
  have he := congrArg (fun z => Multiplicative.toAdd z.left) ((foxLift j).map_mul g h)
  change foxDerivative j (g * h) = foxDerivative j g +
    MonoidAlgebra.of ℤ (FreeGroup I) (foxLift j g).right * foxDerivative j h at he
  simpa only [foxLift_right] using he
theorem foxDerivative_one (j : I) : foxDerivative j 1 = 0 := by
  simp [foxDerivative]

theorem foxDerivative_inv (j : I) (g : FreeGroup I) :
    foxDerivative j g⁻¹ = -(MonoidAlgebra.of ℤ (FreeGroup I) g⁻¹ * foxDerivative j g) := by
  have he := congrArg (fun z => Multiplicative.toAdd z.left) ((foxLift j).map_inv g)
  change foxDerivative j g⁻¹ =
    MonoidAlgebra.of ℤ (FreeGroup I) (foxLift j g).right⁻¹ * (-foxDerivative j g) at he
  simpa only [foxLift_right, mul_neg] using he

theorem foxDerivative_pow (j : I) (g : FreeGroup I) (n : ℕ) :
    foxDerivative j (g ^ n) =
      ∑ k ∈ Finset.range n, MonoidAlgebra.of ℤ (FreeGroup I) (g ^ k) * foxDerivative j g := by
  induction n with
  | zero => simp [foxDerivative_one]
  | succ n ih => rw [pow_succ, foxDerivative_mul, ih, Finset.sum_range_succ]
theorem fox_fundamental [Fintype I] (g : FreeGroup I) :
    ∑ j, foxDerivative j g * (MonoidAlgebra.of ℤ (FreeGroup I) (FreeGroup.of j) - 1) =
      MonoidAlgebra.of ℤ (FreeGroup I) g - 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => simp only [foxDerivative_one, zero_mul, Finset.sum_const_zero, map_one, sub_self]
  | of i => simp [foxDerivative_of]
  | inv_of i ih =>
    simp_rw [foxDerivative_inv, neg_mul, mul_assoc]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ih]
    rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one]
    simp only [neg_sub]
  | mul g h ihg ihh =>
    simp_rw [foxDerivative_mul, add_mul, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ihg, ihh, map_mul]
    noncomm_ring
theorem foxDerivative_commutator (j a b : I) :
    foxDerivative j (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ *
      (FreeGroup.of b)⁻¹) =
    (1 - MonoidAlgebra.of ℤ (FreeGroup I)
      (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹)) * (if a = j then 1 else 0) +
    (MonoidAlgebra.of ℤ (FreeGroup I) (FreeGroup.of a) -
      MonoidAlgebra.of ℤ (FreeGroup I)
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹)) *
      (if b = j then 1 else 0) := by
  simp only [foxDerivative_mul, foxDerivative_inv, foxDerivative_of, map_mul]
  noncomm_ring

theorem foxDerivative_commutator_first (a b : I) (hab : a ≠ b) :
    foxDerivative a (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ *
      (FreeGroup.of b)⁻¹) =
    1 - MonoidAlgebra.of ℤ (FreeGroup I)
      (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹) := by
  simpa only [ite_true, if_neg hab.symm, mul_one, mul_zero, add_zero] using
    foxDerivative_commutator a a b

theorem foxDerivative_commutator_second (a b : I) (hab : a ≠ b) :
    foxDerivative b (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ *
      (FreeGroup.of b)⁻¹) =
    MonoidAlgebra.of ℤ (FreeGroup I) (FreeGroup.of a) -
      MonoidAlgebra.of ℤ (FreeGroup I)
        (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹) := by
  simpa only [ite_true, if_neg hab, mul_one, mul_zero, zero_add] using
    foxDerivative_commutator b a b
noncomputable def foxPrefixSum (j : I) (p : FreeGroup I) :
    List (I × Bool) → MonoidAlgebra ℤ (FreeGroup I)
  | [] => 0
  | (i, true) :: L => (if i = j then MonoidAlgebra.of ℤ (FreeGroup I) p else 0) +
      foxPrefixSum j (p * FreeGroup.of i) L
  | (i, false) :: L =>
      (if i = j then -MonoidAlgebra.of ℤ (FreeGroup I) (p * (FreeGroup.of i)⁻¹) else 0) +
      foxPrefixSum j (p * (FreeGroup.of i)⁻¹) L

theorem foxPrefixSum_eq (j : I) (p : FreeGroup I) (L : List (I × Bool)) :
    foxPrefixSum j p L =
      MonoidAlgebra.of ℤ (FreeGroup I) p * foxDerivative j (FreeGroup.mk L) := by
  induction L generalizing p with
  | nil =>
    change 0 = MonoidAlgebra.of ℤ (FreeGroup I) p * foxDerivative j 1
    rw [foxDerivative_one, mul_zero]
  | cons s L ih =>
    obtain ⟨i, b⟩ := s
    cases b
    · change (if i = j then -MonoidAlgebra.of ℤ (FreeGroup I)
          (p * (FreeGroup.of i)⁻¹) else 0) + foxPrefixSum j (p * (FreeGroup.of i)⁻¹) L =
        MonoidAlgebra.of ℤ (FreeGroup I) p *
          foxDerivative j ((FreeGroup.of i)⁻¹ * FreeGroup.mk L)
      rw [ih, foxDerivative_mul, foxDerivative_inv, foxDerivative_of]
      by_cases h : i = j <;>
        simp only [h, ite_true, ite_false, map_mul, mul_add, mul_zero, mul_one,
          zero_add, mul_neg, mul_assoc, neg_zero]
    · change (if i = j then MonoidAlgebra.of ℤ (FreeGroup I) p else 0) +
          foxPrefixSum j (p * FreeGroup.of i) L =
        MonoidAlgebra.of ℤ (FreeGroup I) p * foxDerivative j (FreeGroup.of i * FreeGroup.mk L)
      rw [ih, foxDerivative_mul, foxDerivative_of]
      by_cases h : i = j <;>
        simp only [h, ite_true, ite_false, map_mul, mul_add, mul_one, zero_add, mul_assoc]

theorem foxDerivative_mk (j : I) (L : List (I × Bool)) :
    foxDerivative j (FreeGroup.mk L) = foxPrefixSum j 1 L := by
  simpa only [map_one, one_mul] using (foxPrefixSum_eq j 1 L).symm
theorem foxDerivative_conjugate (j : I) (a b : FreeGroup I) :
    foxDerivative j (a * b * a⁻¹) =
      (1 - MonoidAlgebra.of ℤ (FreeGroup I) (a * b * a⁻¹)) * foxDerivative j a +
      MonoidAlgebra.of ℤ (FreeGroup I) a * foxDerivative j b := by
  simp only [foxDerivative_mul, foxDerivative_inv, map_mul]
  noncomm_ring
end FreeComplements





