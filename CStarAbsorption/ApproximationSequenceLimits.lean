import CStarAbsorption.ApproximationRecursion
import CStarAbsorption.ApproximationConvergence
import CStarAbsorption.ApproximationLimit
import CStarAbsorption.RecurrentTargets

/-! # Limits and tail estimates for the constructed approximation sequence -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B]

theorem approximationSequence_limits (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (s : ℕ → ApproximationStage τ A Q E) (a : ℕ → A) (ha : DenseRange a)
    (z : ℕ → B) (d k : ℕ → ℝ) (hd : Summable d) (hk : Summable k)
    (hs : ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n)) :
    ∃ φ : A → B, ∃ U : B,
      (∀ x : A, Tendsto (fun n => (s n).map x) atTop (𝓝 (φ x))) ∧
      Tendsto (fun n => (s n).unitary) atTop (𝓝 U) := by
  have hm := approximationSequence_control_mono s (fun n => a n) z d k hs
  have hc : ∀ x : A, ∃ y : B, Tendsto (fun n => (s n).map x) atTop (𝓝 y) := by
    apply isometries_converge_of_dense_summable_control
      (fun n (x : A) => (s n).map x)
      (fun n => (StarAlgEquiv.isometry (s n).map).comp isometry_subtype_coe)
      (Set.range a) ha d hd
    rintro x ⟨j, rfl⟩
    refine ⟨j + 1, ?_⟩
    intro n hn
    rw [dist_comm, dist_eq_norm]
    exact ((hs n).2.2.1 (a j) (Set.mem_insert_of_mem _ (hm hn (hs j).2.1))).le
  choose φ hφ using hc
  obtain ⟨U, hU⟩ := converges_of_eventual_summable_steps
    (fun n => (s n).unitary) k hk 0 (fun n _ => by
      rw [dist_comm, dist_eq_norm]
      exact (hs n).2.2.2.1.le)
  exact ⟨φ, U, hφ, hU⟩

theorem approximationSequence_control_tail (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (s : ℕ → ApproximationStage τ A Q E) (a z : ℕ → B) (d k : ℕ → ℝ)
    (hd : Summable d)
    (hs : ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (φ : A → B) (hφ : ∀ x : A, Tendsto (fun n => (s n).map x) atTop (𝓝 (φ x)))
    (m : ℕ) (x : A) (hx : (x : B) ∈ (s m).control) :
    ‖φ x - (s m).map x‖ ≤ ∑' j, d (m + j) := by
  rw [← dist_eq_norm, dist_comm]
  apply limit_dist_le_summable_tail (fun n => (s n).map x) d hd m _ (φ x) (hφ x)
  intro n hn
  rw [dist_comm, dist_eq_norm]
  exact ((hs n).2.2.1 x (Set.mem_insert_of_mem _
    (approximationSequence_control_mono s a z d k hs hn hx))).le

theorem approximationSequence_limit_witness (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (s : ℕ → ApproximationStage τ A Q E) (a z : ℕ → B) (d k : ℕ → ℝ)
    (hd : Summable d)
    (hs : ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (φ : A → B) (hφ : ∀ x : A, Tendsto (fun n => (s n).map x) atTop (𝓝 (φ x)))
    (n : ℕ) : ∃ y : A, ‖φ y - z n‖ ≤ (∑' j, d (n + 1 + j)) + d n := by
  obtain ⟨y, hy, hc, he⟩ := (hs n).2.2.2.2
  refine ⟨⟨y, hy⟩, ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (φ ⟨y, hy⟩) ((s (n + 1)).map y) (z n)).trans
    (add_le_add (approximationSequence_control_tail τ A Q E s a z d k hd hs φ hφ
      (n + 1) ⟨y, hy⟩ hc) he.le)

theorem approximationSequence_unitary_limit (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (s : ℕ → ApproximationStage τ A Q E) (a z : ℕ → B) (d k : ℕ → ℝ)
    (hk : Summable k)
    (hs : ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (U : B) (hU : Tendsto (fun n => (s n).unitary) atTop (𝓝 U)) :
    star U * U = 1 ∧ U * star U = 1 ∧ ‖U - (s 0).unitary‖ ≤ ∑' n, k n := by
  obtain ⟨hl, hr⟩ := unitary_of_tendsto atTop (fun n => (s n).unitary) U hU
    (fun n => (s n).unitary_left) (fun n => (s n).unitary_right)
  refine ⟨hl, hr, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  apply dist_le_tsum_of_dist_le_of_tendsto₀ k _ hk hU
  intro n
  rw [dist_comm, dist_eq_norm]
  exact (hs n).2.2.2.1.le

/-- Repeated dense targets discharge surjectivity for the constructed limit. -/
theorem approximationSequence_limit_surjective (τ : B → ℂ)
    (A Q E : StarSubalgebra ℂ B) [IsClosed (A : Set B)]
    (s : ℕ → ApproximationStage τ A Q E) (a : ℕ → B)
    (z : ℕ → B) (hz : DenseRange z) (d k : ℕ → ℝ) (hd : Summable d)
    (hs : ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n)
      (z (Nat.unpair n).1) (d n) (k n))
    (φ : A → B) (hφ : ∀ x : A, Tendsto (fun n => (s n).map x) atTop (𝓝 (φ x))) :
    Function.Surjective φ := by
  have hiso : Isometry φ := pointwiseLimit_isometry atTop
    (fun n (x : A) => (s n).map x)
    (fun n => (StarAlgEquiv.isometry (s n).map).comp isometry_subtype_coe) φ hφ
  apply recurrentTargets_surjective φ hiso z hz
    (fun n => (∑' j, d (n + 1 + j)) + d n)
  · have ht := (tendsto_sum_nat_add d).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.add_comm, zero_add] using ht.add hd.tendsto_atTop_zero
  · intro n
    obtain ⟨y, hy⟩ := approximationSequence_limit_witness τ A Q E s a
      (fun n => z (Nat.unpair n).1) d k hd hs φ hφ n
    exact ⟨y, by simpa only [dist_eq_norm] using hy⟩

end CStarAbsorption
