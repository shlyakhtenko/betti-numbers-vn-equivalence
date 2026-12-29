import CStarAbsorption.VonNeumannMonotoneLimits
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace Microstates.VectorWeight
open ContinuousLinearMap CStarAbsorption Filter
open scoped InnerProductSpace ENNReal Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

def value (ξ : H) (T : Op) := ENNReal.ofReal (⟪ξ,T ξ⟫_ℂ).re

omit [CompleteSpace H] in
theorem mono (ξ : H) {T U : Op} (h : T ≤ U) : value ξ T ≤ value ξ U := by
  apply ENNReal.ofReal_le_ofReal
  have e := ((le_def T U).mp h).re_inner_nonneg_right ξ
  change 0 ≤ (⟪ξ,(U-T) ξ⟫_ℂ).re at e
  rwa [sub_apply,inner_sub_right,Complex.sub_re,sub_nonneg] at e

omit [CompleteSpace H] in
theorem positive (ξ : H) {T : Op} (h : 0 ≤ T) : 0 ≤ (⟪ξ,T ξ⟫_ℂ).re := by
  have e := (ContinuousLinearMap.le_def 0 T).mp h
  rw [sub_zero] at e
  exact e.re_inner_nonneg_right ξ

omit [CompleteSpace H] in
theorem add (ξ : H) {T U : Op} (ht : 0 ≤ T) (hu : 0 ≤ U) :
    value ξ (T+U) = value ξ T + value ξ U := by
  rw [value,value,value,add_apply,inner_add_right,Complex.add_re,
    ENNReal.ofReal_add (positive ξ ht) (positive ξ hu)]

def weight (v : ℕ → H) (T : Op) := ⨆ n, value (v n) T

omit [CompleteSpace H] in
theorem order (v : ℕ → H) {T U : Op} (h : T ≤ U) : weight v T ≤ weight v U :=
  iSup_mono fun _ => mono _ h

omit [CompleteSpace H] in
theorem scale (v : ℕ → H) (T : Op) {c : ℝ} (hc : 0 ≤ c) :
    weight v ((c : ℂ) • T) = ENNReal.ofReal c * weight v T := by
  rw [weight,weight,ENNReal.mul_iSup]
  apply iSup_congr
  intro i
  simp only [value,smul_apply,inner_smul_right,Complex.re_ofReal_mul,ENNReal.ofReal_mul hc]

theorem normal {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (N : VonNeumannAlgebra H) (v : ℕ → H)
    (T : I → N.toStarSubalgebra) (S : N.toStarSubalgebra)
    (hp : ∀ i, 0 ≤ T i) (hm : Monotone T) (hs : IsLUB (Set.range T) S) :
    weight v S.val = ⨆ i, weight v (T i).val := by
  apply le_antisymm
  · apply iSup_le
    intro n
    have ht := vonNeumann_positive_tendsto_isLUB N T S hp hm hs (v n)
    have h : Tendsto (fun i => value (v n) (T i).val) atTop (𝓝 (value (v n) S.val)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (Complex.continuous_re.tendsto _ |>.comp (tendsto_const_nhds.inner ht))
    exact le_of_tendsto h (.of_forall fun i =>
      (le_iSup (fun k => value (v k) (T i).val) n).trans
        (le_iSup (fun j => weight v (T j).val) i))
  · exact iSup_le fun i => order v (hs.1 (Set.mem_range_self i))

theorem compression {T p : Op} (ht : 0 ≤ T) (hp : IsStarProjection p)
    (hc : Commute p T) : p*T*p ≤ T := by
  have h := hp.one_sub.isSelfAdjoint.conjugate_le_conjugate ht
  rw [mul_zero,zero_mul,sub_mul,one_mul,mul_sub,mul_one,sub_mul,
    ← hc.eq,mul_assoc p T p,← hc.eq,← mul_assoc,hp.isIdempotentElem.eq,sub_self,sub_zero] at h
  rw [mul_assoc,← hc.eq,← mul_assoc,hp.isIdempotentElem.eq]
  exact sub_nonneg.mp h

end
end Microstates.VectorWeight
