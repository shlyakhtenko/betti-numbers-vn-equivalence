import Microstates.OperatorAverage
import Microstates.Selection
import Microstates.Support
import Microstates.AverageEnergy
import Microstates.MatrixAverage

/-! The final averaging step of Proposition 2.3. No uniform spectral gap
for the individual contractions is needed. -/
namespace Microstates.FullSupport

open Complementation Admissible Selection MatrixTrace MatrixL2 WordBound OperatorAverage
variable {G I : Type*} [Group G] [Fintype I]
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

theorem average_full (P : M) (hp : IsStarProjection P) (hm : InAlgebra P)
    (T : ℕ → M) (hT : ∀ n, T n ∈ matrices P)
    {B : ℝ} (hB : 0 ≤ B) (hl : ∀ n : ℕ, tr P - tr (T n) ≤ B / ((n : ℝ) + 1)) :
    average T ∈ matrices P ∧ Support.projection (average T) = P ∧
    tr (P - average T) ≤ B := by
  have h := MatrixAverage.mem T hp hT
  have hb (n : ℕ) : 0 ≤ T n ∧ T n ≤ P := (hT n).2.2
  have hs := Support.projection_le h.2.2.1 h.2.2.2 hp
  refine ⟨h, eq_of_le_of_tr_eq (Support.projection_mem h.1) hm hs ?_, ?_⟩
  · apply Averaging.support_trace (fun n => tr (T n)) _ B _ hl (tr_mono hs)
    intro n
    apply tr_mono
    exact Support.le_projection (hb n).1 (hb n).2 hp
      (fun _ hx => OperatorAverage.apply_eq_zero T hp hb hx n)
  · rw [tr_sub]
    exact MatrixAverage.trace_loss T hp hT hB hl

/-- From arbitrary tolerances without support control to the same universal
bound, full support, and twice the trace-loss constant. -/
theorem upgrade (P : M) (hp : IsStarProjection P) (hm : InAlgebra P)
    (F : Finset G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℝ, 0 < k → ∃ X ∈ matrices P, tr (P - X) ≤ C / k ∧ Universal X F k)
    {K : ℝ} (hK : 0 < K) :
    ∃ A ∈ matrices P, Support.projection A = P ∧ Universal A F K ∧ tr (P - A) ≤ 2 * C / K := by
  choose T ht hl hu using fun n : ℕ => h (((n : ℝ) + 1) * K / 2) (by positivity)
  have hl' (n : ℕ) : tr P - tr (T n) ≤ 2 * C / K / ((n : ℝ) + 1) := by
    rw [← tr_sub]
    refine (hl n).trans_eq ?_
    field_simp
  obtain ⟨ha,hs,hcost⟩ := average_full P hp hm T ht (by positivity) hl'
  refine ⟨average T, ha, hs, ?_, hcost⟩
  exact AverageEnergy.average_all F T
    (OperatorAverage.summable T hp (fun n => (ht n).2.2)) hu

/-- Reduction of the proposition to the two intersection estimates and the
Gaussian realization. The remaining hypothesis is explicit. -/
theorem from_estimates (P : M) (hp : IsStarProjection P) (hm : InAlgebra P)
    (hre : Kernel.RealEntries P) {F Y : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤)
    {r K : ℝ} (hr : 0 ≤ r) (hin : Estimates P Y r) (hK : 0 < K) :
    ∃ A ∈ matrices P, Support.projection A = P ∧ Universal A F K ∧
      tr (P - A) ≤ 2 * constant F Y r ^ 2 / K :=
  upgrade P hp hm F (sq_nonneg _) (fun _ hk => Selection.select P hp hm hre hF hr hk hin) hK

end Microstates.FullSupport
