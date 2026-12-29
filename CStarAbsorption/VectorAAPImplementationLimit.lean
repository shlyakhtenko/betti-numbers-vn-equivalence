import CStarAbsorption.VectorAAPConvergence

/-! The norm-convergent implementers implement the strong limit on the prescribed algebra. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ω : H} {N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem vectorApproximationSequence_limit_implementation
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (hk : Summable k)
    (f : {b : M.toStarSubalgebra // b.val ∈ N} → H →L[ℂ] H)
    (hf : ∀ b x, Tendsto (fun n => ((s n).map b.val).val x) atTop (𝓝 (f b x))) :
    ∃ U : M.toStarSubalgebra, star U * U = 1 ∧ U * star U = 1 ∧
      ‖U - (s 0).unitary‖ ≤ ∑' n, k n ∧
      ∀ b, b.val.val ∈ E → f b = U.val * b.val.val * star U.val := by
  obtain ⟨U, hU, hUl, hUr, hbound⟩ := vectorApproximationSequence_unitary_limit s a z d k hs hk
  refine ⟨U, hUl, hUr, hbound, ?_⟩
  intro b hb
  have hUv : Tendsto (fun n => (s n).unitary.val) atTop (𝓝 U.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hU
  have hc : Tendsto (fun n => (s n).unitary.val * b.val.val * star (s n).unitary.val)
      atTop (𝓝 (U.val * b.val.val * star U.val)) :=
    (hUv.mul tendsto_const_nhds).mul hUv.star
  apply ContinuousLinearMap.ext
  intro x
  have heval : Continuous (fun T : H →L[ℂ] H => T x) :=
    continuous_id.clm_apply continuous_const
  apply tendsto_nhds_unique (hf b x)
  have hi (n : ℕ) := congrArg (fun c : M.toStarSubalgebra => c.val x)
    ((s n).implemented b.val hb)
  exact (heval.continuousAt.tendsto.comp hc).congr'
    (Eventually.of_forall (fun n => (hi n).symm))

end CStarAbsorption
