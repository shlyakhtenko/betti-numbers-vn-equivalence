import Microstates.Clouds
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Algebra.Subalgebra.Basic

namespace Microstates.CenterProjections
open Clouds Metric
variable {A : Type*} [CStarAlgebra A]

theorem small (a b : A) (ha : a*a = a) (hb : b*b = b) (hc : a*b = b*a)
    (hd : dist a b < 1) : a = a*b := by
  have h : (a-a*b)*(a-b) = a-a*b := by
    rw [mul_sub,sub_mul,sub_mul,mul_assoc a b a,← hc,← mul_assoc a a b,
      mul_assoc a b b,ha,hb,sub_self,sub_zero]
  apply sub_eq_zero.mp
  by_contra hn
  have he := norm_mul_le (a-a*b) (a-b)
  rw [h] at he
  rw [dist_eq_norm] at hd
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) hd)

theorem finite (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ (Subalgebra.center ℂ A)] :
    {a : A | a ∈ Subalgebra.center ℂ A ∧ star a = a ∧ a*a = a}.Finite := by
  classical
  let S := {a : A | a ∈ Subalgebra.center ℂ A ∧ star a = a ∧ a*a = a}
  let z (a : S) : Subalgebra.center ℂ A := ⟨a.val,a.property.1⟩
  letI : ProperSpace (Subalgebra.center ℂ A) := FiniteDimensional.proper ℂ _
  have ht := (isCompact_closedBall (0 : Subalgebra.center ℂ A) 1).totallyBounded
  have hr : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨F,hF,he⟩ := exists_largest ht hr
  have hm (a : S) : z a ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right]
    change ‖a.val‖ ≤ 1
    have hh : ‖star a.val * a.val‖ = ‖a.val‖ * ‖a.val‖ := CStarRing.norm_star_mul_self
    rw [a.property.2.1,a.property.2.2] at hh
    nlinarith
  choose f hf hd using fun a => covers ht hr hF he (hm a)
  let L (a : S) : ↥F := ⟨f a,hf a⟩
  have hi : Function.Injective L := by
    intro a b hab
    have e : f a = f b := congrArg Subtype.val hab
    have hh := hd b
    rw [← e] at hh
    have h : dist a.val b.val < 1 :=
      (dist_triangle_right (z a) (z b) (f a)).trans_lt (by linarith [hd a])
    have hc := Subalgebra.mem_center_iff.mp b.property.1 a.val
    apply Subtype.ext
    exact (small _ _ a.property.2.2 b.property.2.2 hc h).trans
      (hc.trans (small _ _ b.property.2.2 a.property.2.2 hc.symm
        ((dist_comm _ _).trans_lt h)).symm)
  exact Set.finite_coe_iff.mp (Finite.of_injective L hi)

end Microstates.CenterProjections
