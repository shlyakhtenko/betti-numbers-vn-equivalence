import Microstates.Schoenberg
import Microstates.Filtration
import Microstates.KernelInequality

/-! The weights of Section 3 for the regular cocycles of Corollary 2.8. -/
namespace Microstates.CocycleRates

open Complementation FreeComplements Laplacian RotationEstimate
open MeasureTheory Asymptotics
open scoped Microstates.ProductOrder Topology
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

variable {G J : Type*} [Group G] [Fintype J]
  (c : J → G → GroupHilbert G)

noncomputable def row (g h : G) := ∑ j, ‖c j g h‖ ^ 2

noncomputable def vec (g : G) : PiLp 2 (fun _ : J => GroupHilbert G) :=
  WithLp.toLp 2 (fun j => c j g)

omit [Group G] in
theorem row_nonneg (g h : G) : 0 ≤ row c g h :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Group G] in
theorem mass (g : G) : HasSum (row c g) (‖vec c g‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact hasSum_sum fun j _ => Regular.square_sum (c j g)

theorem inversion (hc : ∀ j, IsRegularCocycle (c j)) (g h : G) :
    row c g⁻¹ (g⁻¹ * h) = row c g h := by
  exact Finset.sum_congr rfl fun j _ => by rw [(Regular.inverse_and_distance (hc j) g h).1, norm_neg]

theorem displacement (hc : ∀ j, IsRegularCocycle (c j)) (g h : G) :
    ‖vec c g - vec c h‖ = ‖vec c (g⁻¹ * h)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_rev, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ => (Regular.inverse_and_distance (hc j) g h).2.symm

variable {F : Finset G} {K : ℝ}

theorem mass_eq (c : F → G → GroupHilbert G) :
    CocycleEstimate.cocycleMass (FreeGroup.lift fun g : F => (g : G)) c =
      (fun h => ∑ g ∈ F, row c g h) := by
  funext h
  simp only [CocycleEstimate.cocycleMass, FreeGroup.lift_apply_of, row]
  exact Finset.sum_attach F (fun g => ∑ j, ‖c j g h‖ ^ 2)

theorem scalar (hc : ∀ j, IsRegularCocycle (c j))
    (ho : Laplacian.weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)
    (s : ℝ) (hs : 0 ≤ s) :
    RotationEstimate.weighted (fun h => ∑ g ∈ F, row c g h) (fun g => ‖vec c g‖ ^ 2) s ≤
      K * ∑ g ∈ F, defect (‖vec c g‖ ^ 2) s :=
  Schoenberg.estimate (displacement c hc)
    (summable_sum (f := row c) (fun i _ => (mass c i).summable)) ho s hs

/-- The deterministic part of the first variation with only the two scalar
free Itô identities as stochastic inputs. -/
theorem first_variation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hc : ∀ j, IsRegularCocycle (c j)) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)
    {g : G} (hg : g ∈ F) {U R : ℝ → H} {E : ℝ → G → H}
    (hu : ∀ s ≥ 0, ‖U s‖ = 1)
    (hrem : ∀ t ≥ 0, ‖R t‖ ^ 2 = ‖vec c g‖ ^ 2 *
      ∫ s in (0 : ℝ)..t, 2 * (1 - Real.exp (-(s * ‖vec c g‖ ^ 2) / 2)))
    (hrot : ∀ t ≥ 0, ∀ i ∈ F, ‖E t i‖ ^ 2 = 2 *
      ∫ s in (0 : ℝ)..t, RotationEstimate.weighted (row c i) (fun h => ‖vec c h‖ ^ 2) s) :
    (fun t => (-(‖vec c g‖ ^ 2 / 2)) • (∫ s in (0 : ℝ)..t, U s) + R t + E t g)
      =O[𝓝[>] (0 : ℝ)] (fun t => t) :=
  flow_isBigO (fun i _ => (mass c i).summable) (fun i _ => row_nonneg c i)
    (fun _ => sq_nonneg _) hK (scalar c hc ho) hg hu hrem hrot

end Microstates.CocycleRates
