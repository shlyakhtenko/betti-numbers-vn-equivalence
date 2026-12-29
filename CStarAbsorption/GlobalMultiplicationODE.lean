import CStarAbsorption.FlowProduct
import CStarAbsorption.LocalUnitaryCocycle

/-! # Global differentiable solutions from the local cocycle -/
namespace CStarAbsorption
open scoped NNReal Topology
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]

variable (α : ℝ → B →⋆ₐ[ℂ] B) (hzero : α 0 = 1)
  (hadd : ∀ s t, α (s + t) = α s * α t) (hcont : ∀ s, Continuous (α s))
  (H : B) (K : ℝ≥0) (hK : ∀ t, ‖α t H‖ ≤ K)
  (U : ℝ → B) (ε : ℝ) (hε : 0 < ε) (hU0 : U 0 = 1)
  (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (α t H * U t) t)

include hcont hK hU0 hU

theorem globalizeLocalCocycle_hasDerivAt_zero :
    HasDerivAt (globalizeLocalCocycle α hzero hadd U ε hε) H 0 := by
  have hd := hU 0 (show (0 : ℝ) ∈ Set.Ioo (-ε) ε by constructor <;> linarith)
  rw [hzero, hU0, mul_one] at hd
  change HasDerivAt U H 0 at hd
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [hn] with t ht
  exact globalizeLocalCocycle_local α hzero hadd U ε hε hU0
    (multiplicationODE_local_cocycle α hadd hcont H K hK U ε hU0 hU) t ht

theorem globalizeLocalCocycle_hasDerivAt (t : ℝ) :
    HasDerivAt (globalizeLocalCocycle α hzero hadd U ε hε)
      (α t H * globalizeLocalCocycle α hzero hadd U ε hε t) t := by
  let V := globalizeLocalCocycle α hzero hadd U ε hε
  let Fℂ : B →L[ℂ] B := { (α t).toLinearMap with cont := hcont t }
  let F := Fℂ.restrictScalars ℝ
  have hz : HasDerivAt (fun s : ℝ => V (s - t)) H t := by
    simpa only [one_smul] using
      (globalizeLocalCocycle_hasDerivAt_zero α hzero hadd hcont H K hK U ε hε hU0 hU).scomp_of_eq t
        ((hasDerivAt_id t).sub_const t) (by simp)
  have hd := (F.hasFDerivAt.comp_hasDerivAt t hz).mul_const (V t)
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  have he := globalizeLocalCocycle_add α hzero hadd U ε hε hU0
    (multiplicationODE_local_cocycle α hadd hcont H K hK U ε hU0 hU) t (s - t)
  simpa only [add_sub_cancel] using he

omit hU0 hU in
include hzero hadd in
theorem multiplicationODE_global_exists [NormOneClass B] [CompleteSpace B]
    (horbit : Continuous (fun t => α t H)) :
    ∃ V : ℝ → B, V 0 = 1 ∧ (∀ t, HasDerivAt V (α t H * V t) t) ∧
      Continuous (fun t => α t H * V t) := by
  obtain ⟨ε, hε, U, hU0, _, hU⟩ :=
    multiplicationODE_local_exists (fun t => α t H) horbit K hK
  let V := globalizeLocalCocycle α hzero hadd U ε hε
  have hd := globalizeLocalCocycle_hasDerivAt α hzero hadd hcont H K hK U ε hε hU0 hU
  refine ⟨V, ?_, hd, ?_⟩
  · exact (globalizeLocalCocycle_local α hzero hadd U ε hε hU0
      (multiplicationODE_local_cocycle α hadd hcont H K hK U ε hU0 hU) 0
      (by simpa using hε)).trans hU0
  · exact horbit.mul (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt))

end CStarAbsorption
