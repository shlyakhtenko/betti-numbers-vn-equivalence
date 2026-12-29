import CStarAbsorption.VectorAAPConvergence

/-! L2-density of retained controls gives convergence on the whole source algebra. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ω : H} {N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem vectorApproximationStage_dist (s : VectorApproximationStage M Ω N Q E)
    (a b : M.toStarSubalgebra) :
    dist ((s.map a).val Ω) ((s.map b).val Ω) = dist (a.val Ω) (b.val Ω) :=
  vectorStateHom_dist M.toStarSubalgebra Ω Ω
    (M.toStarSubalgebra.subtype.comp (s.map : M.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra)) s.trace a b

theorem vectorApproximationSequence_source_limit
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (hd : Summable d)
    (hdense : ∀ b : M.toStarSubalgebra, b.val ∈ N → ∀ ε : ℝ, 0 < ε →
      ∃ j, dist (b.val Ω) ((a j).val Ω) < ε)
    (b : M.toStarSubalgebra) (hb : b.val ∈ N) :
    ∃ y : H, Tendsto (fun n => ((s n).map b).val Ω) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := hdense b hb (ε / 3) (by positivity)
  obtain ⟨y, hy⟩ := vectorApproximationSequence_control_limit s a z d k hs hd (j + 1)
    (a j) (hs j).2.1
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
  refine ⟨K, ?_⟩
  intro m hm n hn
  have hmid := hK m hm n hn
  have ht := dist_triangle (((s m).map b).val Ω) (((s m).map (a j)).val Ω)
    (((s n).map b).val Ω)
  have hu := dist_triangle (((s m).map (a j)).val Ω) (((s n).map (a j)).val Ω)
    (((s n).map b).val Ω)
  rw [vectorApproximationStage_dist] at ht
  rw [vectorApproximationStage_dist, dist_comm ((a j).val Ω) (b.val Ω)] at hu
  linarith

end CStarAbsorption
