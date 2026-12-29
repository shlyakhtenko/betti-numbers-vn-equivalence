import Microstates.FieldBound
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Microstates.FieldSeries
open CStarAbsorption FreeConjugation WickChain Filter Topology
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {D : Option I → StarSubalgebra ℂ A} {S : I → A}
    (hf : Free τ.positiveMap.toLinearMap D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ.positiveMap.toLinearMap (S j)) (ha : ∀ j, IsSelfAdjoint (S j))

abbrev Space (I : Type) := lp (fun _ : I => ℝ) 2

theorem square (a : Space I) : HasSum (fun i => a i ^ 2) (‖a‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
    (lp.hasSum_inner (𝕜 := ℝ) a a)

include hf hs hw ha

theorem series (a : Space I) : Summable (fun i => a i • S i) := by
  apply summable_iff_vanishing.mpr
  intro U hU
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,h⟩ := summable_iff_vanishing.mp (square a).summable
    (Set.Iio ((ε/2)^2)) (gt_mem_nhds (by positivity))
  refine ⟨s,fun t ht => hsub ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  apply lt_of_le_of_lt (FieldBound.bound τ hf hs hw ha t a)
  have b : Real.sqrt (∑ i ∈ t, a i ^ 2) < ε/2 :=
    (Real.sqrt_lt (by positivity) (by positivity)).mpr (h t ht)
  linarith

theorem bound (a : Space I) : ‖∑' i, a i • S i‖ ≤ 2 * ‖a‖ := by
  have h : Tendsto (fun t : Finset I => ∑ i ∈ t, a i ^ 2) atTop (𝓝 (‖a‖ ^ 2)) := square a
  have k := (series τ hf hs hw ha a).hasSum
  have hl : Tendsto (fun t : Finset I => FieldBound.sum t a S) atTop
      (𝓝 (∑' i, a i • S i)) := k
  have e := le_of_tendsto_of_tendsto hl.norm (h.sqrt.const_mul 2)
    (Eventually.of_forall fun t => FieldBound.bound τ hf hs hw ha t a)
  rwa [Real.sqrt_sq (norm_nonneg a)] at e

def map (hf : Free τ.positiveMap.toLinearMap D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ.positiveMap.toLinearMap (S j)) (ha : ∀ j, IsSelfAdjoint (S j)) : Space I →L[ℝ] A :=
  LinearMap.mkContinuous
    ({ toFun := fun a => ∑' i, a i • S i
       map_add' := by
         intro x y
         simp only [lp.coeFn_add,Pi.add_apply,add_smul]
         exact (series τ hf hs hw ha x).tsum_add (series τ hf hs hw ha y)
       map_smul' := by
         intro c x
         simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
         exact (series τ hf hs hw ha x).tsum_const_smul c } : Space I →ₗ[ℝ] A)
    2 (bound τ hf hs hw ha)

theorem hasSum (a : Space I) :
    HasSum (fun i => a i • S i) (map τ hf hs hw ha a) :=
  (series τ hf hs hw ha a).hasSum

theorem symmetric (a : Space I) : IsSelfAdjoint (map τ hf hs hw ha a) := by
  have h : Tendsto (fun t : Finset I => FieldBound.sum t a S) atTop
      (𝓝 (map τ hf hs hw ha a)) := hasSum τ hf hs hw ha a
  exact tendsto_nhds_unique_of_eventuallyEq h.star h
    (Eventually.of_forall fun t => (FieldBound.self ha t a).star_eq)

theorem single [DecidableEq I] (i : I) :
    map τ hf hs hw ha (lp.single 2 i 1) = S i := by
  change ∑' j, (lp.single 2 i 1 : Space I) j • S j = _
  rw [tsum_eq_single i]
  · simp
  intro j hj
  simp [lp.single_apply, hj]

end
end Microstates.FieldSeries
