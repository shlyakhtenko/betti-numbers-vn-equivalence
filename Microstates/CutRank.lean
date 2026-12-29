import Microstates.CutModels
import Microstates.FiniteTolerance

namespace Microstates.CutRank
open MatrixTuple MatrixCut JointTrace NearModels Filter Topology
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A] {M N : ℕ → ℕ}
  {D : Subalgebra ℂ (A × (∀ k, Mat (M k)))} {p : A} {τ : A →ₗ[ℂ] ℂ}

theorem growth [∀ k, NeZero (M k)] (ht : traceLimit D τ atTop)
    (hm : Tendsto M atTop atTop) (hn : τ p ≠ 0) (c : ∀ k, Cut (M k) (N k))
    (hc : models D p (fun k => proj (c k))) : Tendsto N atTop atTop := by
  have hp := norm_pos_iff.mpr hn
  have h := (NearModels.limit ht hc).norm
  simp only [weight,norm_div,Complex.norm_natCast] at h
  have hg : Tendsto (fun k => (M k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  refine tendsto_atTop.2 fun l => ?_
  filter_upwards [h.eventually (Ioi_mem_nhds (half_lt_self hp)),
    hg.eventually (eventually_ge_atTop ((l:ℝ)/(‖τ p‖/2)))] with k hk hl
  have hM : 0 < (M k : ℝ) := by exact_mod_cast NeZero.pos (M k)
  have hlt := (lt_div_iff₀ hM).mp hk
  have hle := (div_le_iff₀ (half_pos hp)).mp hl
  have hfinal : (l:ℝ) ≤ N k := by linarith
  exact_mod_cast hfinal

open MicrostateProfile
open scoped Matrix Matrix.Norms.L2Operator

theorem realize [∀ k, NeZero (M k)] (ht : traceLimit D τ atTop)
    (hm : Tendsto M atTop atTop) (hn : τ p ≠ 0) (hp : p*p = p)
    (c : ∀ k, Cut (M k) (N k)) (hc : models D p (fun k => proj (c k)))
    {n : ℕ} {X : Fin n → A} {u : ∀ k, Fin n → Mat (M k)}
    (hx : ∀ i, models D (X i) (fun k => u k i)) (hz : ∀ i, X i*p = p*X i)
    {R : ℝ} (hb : ∀ k i, ‖u k i‖ ≤ R) (ha : ∀ k i, (u k i).IsHermitian)
    (σ : A →ₗ[ℂ] ℂ) (hs : ∀ a, σ a = τ (p*a) / τ p) :
    Approximable σ X R := by
  intro t
  have hw : ∀ᶠ k in atTop, ∀ w ∈ {w : List (Fin n) | w.length ≤ t.m},
      ‖tr (word (fun i => compress (c k) (u k i)) w) - σ (word X w)‖ < t.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) t.m)).2 fun w _ => ?_
    simpa only [hs,dist_eq_norm] using Metric.tendsto_nhds.mp
      (CutModels.compressed ht hp hn c hc hx hz w) t.γ t.pos
  refine frequently_atTop.mpr fun l => ?_
  obtain ⟨k,hk,hk'⟩ := (hw.and ((growth ht hm hn c hc).eventually
    (eventually_ge_atTop (l+1)))).exists
  haveI : NeZero (N k) := ⟨by omega⟩
  have hsa (i) : (compress (c k) (u k i)).IsHermitian := by
    show (compress (c k) (u k i))ᴴ = _
    simp only [compress,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      (ha k i).eq,Matrix.mul_assoc]
  exact ⟨N k,by omega,ofMatrices _ hsa,fun i => (MatrixCut.op _ _).trans (hb k i),
    fun w _ hl => hk w hl⟩

end
end Microstates.CutRank
