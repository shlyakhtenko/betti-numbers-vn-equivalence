import Microstates.FieldSeries

namespace Microstates.FieldLaw
open CStarAbsorption FreeConjugation WickChain Filter Topology FieldSeries
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {D : Option I → StarSubalgebra ℂ A} {S : I → A}
    (hf : Free τ.positiveMap.toLinearMap D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ.positiveMap.toLinearMap (S j)) (ha : ∀ j, IsSelfAdjoint (S j))

omit [PartialOrder A] [StarOrderedRing A] in
theorem continuous_wick (n : ℕ) : Continuous (fun x : A => wick x n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_id
    | n+2 => exact (continuous_id.mul (ih (n+1) (by omega))).sub (ih n (by omega))

include hf hs hw ha in
theorem standard (a : Space I) (hn : ‖a‖ = 1) :
    Standard τ.positiveMap.toLinearMap (FieldSeries.map τ hf hs hw ha a) := by
  let r (t : Finset I) := Real.sqrt (∑ i ∈ t, a i ^ 2)
  have e : Tendsto (fun t : Finset I => ∑ i ∈ t, a i ^ 2) atTop (𝓝 (‖a‖^2)) := square a
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [hn,one_pow,Real.sqrt_one] using e.sqrt
  have h : Tendsto (fun t : Finset I => FieldBound.sum t a S) atTop
      (𝓝 (FieldSeries.map τ hf hs hw ha a)) := FieldSeries.hasSum τ hf hs hw ha a
  have hl := (hr.inv₀ one_ne_zero).smul h
  rw [inv_one,one_smul] at hl
  intro n
  have hc := (map_continuous τ.positiveMap).comp (continuous_wick (A := A) (n+1))
  refine tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp hl) tendsto_const_nhds ?_
  filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with t ht
  have hp : 0 < r t := ht
  have he : r t ^ 2 = ∑ i ∈ t, a i ^ 2 := Real.sq_sqrt (by positivity)
  have hn' : ∑ i ∈ t, (a i / r t)^2 = 1 := by
    simp only [div_pow,← Finset.sum_div,← he,div_self (pow_ne_zero 2 hp.ne')]
  have eq : (r t)⁻¹ • FieldBound.sum t a S = FieldBound.sum t (fun i => a i / r t) S := by
    rw [FieldBound.sum,FieldBound.sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,div_eq_inv_mul]
  change τ.positiveMap (wick ((r t)⁻¹ • FieldBound.sum t a S) (n+1)) = 0
  rw [eq]
  exact FieldBound.normal τ hf hs hw t _ hn' n

end
end Microstates.FieldLaw
