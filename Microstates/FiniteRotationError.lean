import Microstates.GridError
import Microstates.RotationEstimate

namespace Microstates.FiniteRotationError
open CStarAbsorption Filter ProjectedLimit RotationEstimate InverseRotation TraceDistance
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A} {S V R : ℝ → I → A}
    {t : ℝ}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem shrinking (t : ℝ) : MeshZero (DyadicMesh.mesh t) (fun n => 2^n) := by
  intro δ hδ
  have h : Tendsto (fun n : ℕ => t / (2:ℝ)^n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := t)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with n hn
  intro k _
  rw [DyadicMesh.length]
  exact hn

theorem identity (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (h0 : ∀ i, S 0 i = 0) (hv : StepIsometry.Adapted W V)
    (hu : ∀ s i, V s i ∈ unitary A) (F : Finset I) (w : I → ℂ) (ht : 0 < t)
    (r : I → ℝ) (hd : ∀ s ≥ 0, ∀ i, 1 - ‖τ.positiveMap (V s i)‖^2 = defect (r i) s)
    (hl : ∀ i, Tendsto (fun n => J (RotationCauchy.approx (fun s => V s i)
      (fun s => S s i) t n)) atTop (𝓝 (J (R t i)))) :
    square τ.positiveMap.toLinearMap ((∑ i ∈ F, w i • S t i) - ∑ i ∈ F, w i • R t i) =
      2 * ∫ s in (0:ℝ)..t, ∑ i ∈ F, ‖w i‖^2 * defect (r i) s := by
  let f (s : ℝ) := ∑ i ∈ F, ‖w i‖^2 * defect (r i) s
  have cf : Continuous f := by unfold f defect; fun_prop
  have q := riemann (f := f) (g := fun _ => f) ht.le (MeshSample.partition ht)
    (shrinking t) cf.continuousOn (by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun _ _ _ => by simpa)
  have l : Tendsto (fun n => J (GridError.weighted F w V S (DyadicMesh.mesh t n) (2^n)))
      atTop (𝓝 (J (∑ i ∈ F, w i • R t i))) := by
    simp only [GridError.weighted,map_sum,map_smul]
    exact tendsto_finsetSum F (fun i _ => (tendsto_const_nhds (x := w i)).smul (hl i))
  have d := ((tendsto_const_nhds (x := J (∑ i ∈ F, w i • S t i))).sub l).norm.pow 2
  simp only [← map_sub,← RotationCauchy.sq] at d
  apply tendsto_nhds_unique d
  refine (q.const_mul 2).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [GridError.error τ h h0 hv hu F w (MeshSample.partition ht n),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [mul_left_comm,Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hd _ ((MeshSample.partition ht n).nonneg k)]
  ring

end
end Microstates.FiniteRotationError
