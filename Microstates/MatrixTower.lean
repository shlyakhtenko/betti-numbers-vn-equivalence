import Microstates.WordContinuity
import Microstates.QuotientLift

/-! Approximation inside a hyperfinite algebra. Only L² density of
self-adjoint matrices is needed. Functional calculus supplies norm control. -/
namespace Microstates.MatrixTower
open MatrixTuple TracialAction TraceClip Filter Topology MicrostateProfile
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {R : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {τ : R →ₚ[ℂ] ℂ} {n : ℕ}

local instance matCStar (N : ℕ) : CStarAlgebra (Mat N) where

structure Tower (τ : R →ₚ[ℂ] ℂ) where
  size : ℕ → ℕ
  grows : Tendsto size atTop atTop
  incl : ∀ k, Mat (size k) →⋆ₐ[ℂ] R
  trace : ∀ k a, τ (incl k a) = tr a
  dense : ∀ a : R, IsSelfAdjoint a → ∃ b : ∀ k, selfAdjoint (Mat (size k)),
    Tendsto (fun k => embed τ (incl k (b k).val)) atTop (𝓝 (embed τ a))

variable (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))

include ht in
theorem bounded {a : R} (ha : IsSelfAdjoint a) :
    ∃ b : ∀ k, selfAdjoint (Mat (D.size k)), (∀ k, ‖(b k).val‖ ≤ ‖a‖) ∧
      Tendsto (fun k => embed τ (D.incl k (b k).val)) atTop (𝓝 (embed τ a)) := by
  obtain ⟨b,hb⟩ := D.dense a ha
  let v (k) := selfAdjointClip ‖a‖ (b k).val
  refine ⟨fun k => ⟨v k,selfAdjointClip_isSelfAdjoint _ (norm_nonneg a) _⟩,
    fun k => selfAdjointClip_norm_le_radius _ (norm_nonneg a) _,?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hb ε hε] with k hk
  have hv : IsSelfAdjoint (b k).val := (b k).property
  have hi : IsSelfAdjoint (D.incl k (b k).val) := by
    rw [IsSelfAdjoint,← map_star,hv.star_eq]
  have he : D.incl k (v k) = selfAdjointClip ‖a‖ (D.incl k (b k).val) := by
    unfold v
    rw [selfAdjointClip_eq_cfc_clamp _ _ hv,selfAdjointClip_eq_cfc_clamp _ _ hi]
    exact (D.incl k).map_cfc _ _ (by fun_prop) (QuotientLift.continuous _) hv hi
  change dist (embed τ (D.incl k (v k))) (embed τ a) < ε
  rw [he,dist_eq_norm,← map_sub]
  rw [dist_eq_norm,← map_sub] at hk
  exact (selfAdjointClip_traceL2_le τ ht _ _ _ ha hi le_rfl).trans_lt hk

theorem words (k : ℕ) (x : Fin n → Mat (D.size k)) (w : List (Fin n)) :
    D.incl k (word x w) = word (fun i => D.incl k (x i)) w := by
  induction w with
  | nil => exact map_one _
  | cons i w ih => rw [word_cons,map_mul,ih,word_cons]

include ht in
theorem moments (Y : Fin n → R) (hs : ∀ i, IsSelfAdjoint (Y i)) :
    ∃ x : ∀ k, Space n (D.size k),
      (∀ k i, ‖matrix (x k) i‖ ≤ ‖Y i‖) ∧
      ∀ w, Tendsto (fun k => tr (word (matrix (x k)) w)) atTop (𝓝 (τ (word Y w))) := by
  choose b hb hv using fun i => bounded D ht (hs i)
  let x : ∀ k, Space n (D.size k) := fun k i => b i k
  refine ⟨x, fun k i => hb i k,fun w => ?_⟩
  let z := fun k i => D.incl k (matrix (x k) i)
  have hn (k i) : ‖z k i‖ ≤ ‖Y‖ :=
    (NonUnitalStarAlgHom.norm_apply_le (D.incl k) _).trans ((hb i k).trans (norm_le_pi_norm Y i))
  have he (k) : tr (word (matrix (x k)) w) = τ (word (z k) w) := by
    rw [← D.trace k,words]
  simp_rw [he]
  exact WordContinuity.moments (Y := z) ht hv hn w

end
end Microstates.MatrixTower
