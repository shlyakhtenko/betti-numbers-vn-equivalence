import Microstates.FieldWick
import Microstates.WickNorm

namespace Microstates.FieldBound
open CStarAbsorption FreeConjugation WickChain FieldWick
open scoped ComplexOrder
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {D : Option I → StarSubalgebra ℂ A} {S : I → A}
    (hf : Free τ.positiveMap.toLinearMap D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ.positiveMap.toLinearMap (S j)) (ha : ∀ j, IsSelfAdjoint (S j))
    (t : Finset I) (a : I → ℝ)

def sum (S : I → A) := ∑ i ∈ t, a i • S i

omit [PartialOrder A] [StarOrderedRing A] in
include ha in
theorem self : IsSelfAdjoint (sum t a S) := by
  unfold IsSelfAdjoint sum
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_smul,star_trivial,(ha i).star_eq]

omit [StarOrderedRing A] in
include hf hs hw in
theorem normal (h : ∑ i ∈ t, a i ^ 2 = 1) :
    Standard τ.positiveMap.toLinearMap (sum t a S) := by
  have hn : ∑ i ∈ t, (a i : ℂ)^2 = 1 := by exact_mod_cast h
  simpa only [field,sum,Complex.coe_smul] using
    FieldWick.standard τ.normalized hf hs hw t (fun i => (a i : ℂ)) hn

include hf hs hw ha in
theorem bound :
    ‖sum t a S‖ ≤ 2 * Real.sqrt (∑ i ∈ t, a i ^ 2) := by
  obtain h | h := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (sum t a S) 0,norm_zero]; positivity
  let r := Real.sqrt (∑ i ∈ t, a i ^ 2)
  have he : r^2 = ∑ i ∈ t, a i ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr.eq_or_lt with h0|hp
  · rw [← h0,zero_pow (by decide)] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp he.symm
    have e : sum t a S = 0 := Finset.sum_eq_zero fun i hi => by
      rw [sq_eq_zero_iff.mp (hz i hi),zero_smul]
    rw [e,norm_zero]; positivity
  have hn : ∑ i ∈ t, (a i / r)^2 = 1 := by
    simp only [div_pow,← Finset.sum_div,← he, div_self (pow_ne_zero 2 hp.ne')]
  have hh := WickNorm.bound τ (self ha t (fun i => a i / r))
    (normal τ hf hs hw t _ hn)
  have eq : sum t a S = r • sum t (fun i => a i / r) S := by
    rw [sum,sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,mul_div_cancel₀ _ hp.ne']
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hh hp.le).trans_eq (mul_comm _ _)

end
end Microstates.FieldBound
