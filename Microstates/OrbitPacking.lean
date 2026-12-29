import Microstates.OrbitChart
import Microstates.OrbitGaussian

namespace Microstates.OrbitPacking
open MeasureTheory Metric MatrixTuple OrbitGaussian GUE Clouds Real
open scoped GaussianPacking
noncomputable section
variable {N : ℕ} {r R L K C D : ℝ}

theorem fiber (hn : 0 < N) (hr : 0 < r) (hR : 0 < R) (hL : 0 < L)
    {s : Set (Sample N)} (T : Space 1 N →L[ℝ] Space 1 N)
    (hd : LinearMap.det T.toLinearMap ≠ 0)
    (hD : |(LinearMap.det T.toLinearMap)⁻¹| ≤ D ^ (N^2))
    (hC : ‖T‖ ≤ C) (F : Sample N → Space 1 N)
    (hf : ∀ ω ∈ s, ‖F ω‖ ≤ K)
    (ht : ∀ ω ∈ s, ‖T (F ω)‖ ≤ R*r)
    (hi : ∀ ω ∈ s, ∀ η ∈ s, dist (H N ω) (H N η) ≤ L * dist (F ω) (F η)) :
    (law N).real s ≤ (D * (C + 1 + 2*R) * √(exp 1) * L * 2 * r) ^ (N^2) := by
  have h := OrbitChart.bound T hd hr hR hL.le hf ht hi
    (OrbitGaussian.ball hn (by positivity : 0 < L * (2*r)))
  rw [MatrixTuple.finrank,one_mul] at h
  refine h.trans ?_
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ ‖T‖ + 1 + 2*R)
    (show ‖T‖ + 1 + 2*R ≤ C + 1 + 2*R by linarith) (N^2)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hD hc (by positivity) ((abs_nonneg _).trans hD)) (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow]
  congr 1
  ring

variable {X : Type*} [MetricSpace X]

/-- One ordinary packing ball meets at most one of the separated orbits.
Each orbit requires many ordinary balls by the probability estimate. -/
theorem compare (hC : 0 ≤ C) (hn : 0 < N) (hr : 0 < r)
    {E : Set X} (he : TotallyBounded E) (S : Finset X)
    (Z : X → Sample N → X)
    (hz : ∀ x ∈ S, ∀ ω ∈ good N, Z x ω ∈ E)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ ω ∈ good N, ∀ η ∈ good N,
      4*r ≤ dist (Z x ω) (Z y η))
    (hb : ∀ x ∈ S, ∀ z, (law N).real {ω | ω ∈ good N ∧ dist (Z x ω) z < 2*r}
      ≤ (C*r) ^ (N^2)) :
    (S.card : ℝ) * (1/2) ≤ (number r E : ℝ) * (C*r) ^ (N^2) := by
  classical
  obtain ⟨Y,hY,hm⟩ := exists_largest he hr
  let A (x z : X) := {ω | ω ∈ good N ∧ dist (Z x ω) z < 2*r}
  have hc (x : X) (hx : x ∈ S) : 1/2 ≤ ∑ z ∈ Y, (law N).real (A x z) := by
    have hu : good N ⊆ ⋃ z ∈ Y, A x z := by
      intro ω hω
      obtain ⟨z,hz',hd⟩ := covers he hr hY hm (hz x hx ω hω)
      exact Set.mem_iUnion₂.mpr ⟨z,hz',hω,hd⟩
    exact (mass hn).trans ((measureReal_mono hu (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le Y _))
  have h := Finset.sum_le_sum hc
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at h
  refine h.trans ?_
  rw [← hm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hex : ∃ x ∈ S, (A x z).Nonempty
  · obtain ⟨x,hx,ω,hω,hx'⟩ := hex
    rw [Finset.sum_eq_single_of_mem x hx]
    · exact hb x hx z
    intro y hy hyx
    have hem : A y z = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro η ⟨hη,hy'⟩
      have hsep := hs x hx y hy hyx.symm ω hω η hη
      have ht := dist_triangle_right (Z x ω) (Z y η) z
      linarith
    rw [hem,measureReal_empty]
  · have hzero (x) (hx : x ∈ S) : A x z = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun h => hex ⟨x,hx,h⟩
    rw [Finset.sum_eq_zero (fun x hx => by rw [hzero x hx,measureReal_empty])]
    exact pow_nonneg (by positivity) _

end
end Microstates.OrbitPacking
