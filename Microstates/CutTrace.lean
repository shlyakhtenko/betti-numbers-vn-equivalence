import Microstates.CutNorm
import Microstates.JoinBound

/-!
# Integrated trace bound for the random diagonal cuts in Lemma 2.6

The vector functional defining the matrix trace can be evaluated on a compressed
cut by taking the squared norm of each cut column. Integration then uses only the
common mass of the coordinate sets. No pointwise cyclic trace identity is needed.
-/

namespace Microstates.CutTrace

open Complementation MeasureTheory MatrixTrace CutNorm

noncomputable section
variable {G F Ω : Type*} [Group G] [Fintype F] [MeasurableSpace Ω] {μ : Measure Ω}
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
variable {R : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G)}

theorem tr_sum {I : Type*} (Y : Finset I) (f : I → M) :
    tr (∑ g ∈ Y, f g) = ∑ g ∈ Y, tr (f g) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tr_add, ih]

theorem tr_gram [DecidableEq F] (A : M) :
    tr (star A * A) = ∑ j, ‖A (PiLp.single 2 j (groupDelta (1 : G)))‖ ^ 2 := by
  simp only [tr_star_mul_self, PiLp.norm_sq_eq_of_L2, Blocks.block_apply]

/-- A field of projections with constant integrated squared norm factor c has
integrated trace c times the trace of the constant compressing projection. -/
theorem integrated_compression (hR : IsStarProjection R) (p : Ω → M)
    (hp : ∀ ω, IsStarProjection (p ω)) {c : ℝ}
    (hn : ∀ x : W, MemLp (fun ω => p ω x) 2 μ ∧
      (∫ ω, ‖p ω x‖ ^ 2 ∂μ) = c * ‖x‖ ^ 2) :
    Integrable (fun ω => tr (R * p ω * R)) μ ∧
      (∫ ω, tr (R * p ω * R) ∂μ) = tr R * c := by
  classical
  let x (j : F) := R (PiLp.single 2 j (groupDelta (1 : G)))
  have hi (j : F) : Integrable (fun ω => ‖p ω (x j)‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hn (x j)).1.1).mp (hn (x j)).1
  have he (ω : Ω) : tr (R * p ω * R) = ∑ j, ‖p ω (x j)‖ ^ 2 := by
    have h : star (p ω * R) * (p ω * R) = R * p ω * R := by
      rw [star_mul, hR.isSelfAdjoint.star_eq, (hp ω).isSelfAdjoint.star_eq,
        ← mul_assoc, mul_assoc R, (hp ω).isIdempotentElem.eq]
    rw [← h, tr_gram]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  have hr : tr R = ∑ j, ‖x j‖ ^ 2 := by
    simpa only [hR.isSelfAdjoint.star_eq, hR.isIdempotentElem.eq] using tr_gram R
  rw [integral_finsetSum _ (fun j _ => hi j), hr, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (hn (x j)).2

variable (a : CutAction.Data G Ω)

/-- The translate indexed by g retains coordinate k when ω belongs to S(g⁻¹k). -/
def translate (F : Type*) (ω : Ω) (g : G) :=
  cut (fun k => a.S (g⁻¹ * k)) F ω

theorem diff_eq (ω : Ω) (g : G) :
    (1 - diag a F ω) * translate a F ω g = cut (fun k => a.S (g⁻¹ * k) \ a.S k) F ω := by
  unfold diag translate cut
  rw [← DiagonalCut.projection_compl, DiagonalCut.projection_mul]
  congr 1
  ext k
  exact and_comm

variable [Countable G]

theorem diag_trace (hR : IsStarProjection R) :
    Integrable (fun ω => tr (R * diag a F ω * R)) a.μ ∧
      (∫ ω, tr (R * diag a F ω * R) ∂a.μ) = tr R := by
  simpa only [mul_one] using integrated_compression (μ := a.μ) hR (diag a F)
    (fun _ => DiagonalCut.isStarProjection _ _) (c := 1)
    (fun x => ⟨diag_memLp a x, (diag_norm a x).trans (one_mul _).symm⟩)

theorem diff_trace (hR : IsStarProjection R) (g : G) :
    Integrable (fun ω => tr (R * ((1 - diag a F ω) * translate a F ω g) * R)) a.μ ∧
      (∫ ω, tr (R * ((1 - diag a F ω) * translate a F ω g) * R) ∂a.μ) =
        tr R * (1 - a.q g) := by
  simp_rw [diff_eq]
  exact integrated_compression hR _ (fun _ => DiagonalCut.isStarProjection _ _) (diff_norm a g)

/-- Integrate the compressed join inequality. The kernel hypothesis is used
pointwise, with no assumption that Y contains the identity. -/
theorem bound (Y : Finset G) (D : Ω → M) (hR : IsStarProjection R)
    (hD : ∀ ω, IsStarProjection (D ω))
    (hker : ∀ ω x, (∀ g ∈ Y, translate a F ω g x = 0) → D ω x = 0)
    (hRD : ∀ ω, R * D ω = D ω) (hi : Integrable (fun ω => tr (D ω)) a.μ) :
    (∫ ω, tr (D ω) ∂a.μ) - tr R ≤ tr R * ∑ g ∈ Y, (1 - a.q g) := by
  let f (g : G) (ω : Ω) := tr (R * ((1 - diag a F ω) * translate a F ω g) * R)
  have h (ω : Ω) : tr (D ω) - tr (R * diag a F ω * R) ≤ ∑ g ∈ Y, f g ω := by
    have hp : IsStarProjection (diag a F ω) := DiagonalCut.isStarProjection _ _
    have hle := JoinBound.compressed (translate a F ω) Y hp
      (fun _ => DiagonalCut.isStarProjection _ _)
      (fun _ => DiagonalCut.commute _ _ _) (fun _ _ => DiagonalCut.commute _ _ _)
      (hD ω) (hker ω) hR (hRD ω)
    have ht := tr_mono hle
    rw [tr_sub, tr_sum] at ht
    exact ht
  have hfi (g : G) : Integrable (f g) a.μ := (diff_trace a hR g).1
  obtain ⟨hpi, hpe⟩ := diag_trace a hR
  have hbound := integral_mono (hi.sub' hpi) (integrable_finsetSum Y (fun g _ => hfi g)) h
  rw [integral_sub hi hpi, hpe, integral_finsetSum Y (fun g _ => hfi g)] at hbound
  rw [Finset.mul_sum]
  exact hbound.trans_eq (Finset.sum_congr rfl fun g _ => (diff_trace a hR g).2)

end

end Microstates.CutTrace
