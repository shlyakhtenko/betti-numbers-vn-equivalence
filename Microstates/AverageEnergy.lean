import Microstates.MatrixL2
import Microstates.Averaging

/-!
# Dyadic averaging of the matrix energy in Proposition 2.3

Multiplication by the square root of the test function turns the energy into
a squared Hilbert norm. The resulting map is continuous and real-linear on
operators, so it takes the operator-norm sum to the sum required by Jensen.
-/

namespace Microstates.AverageEnergy

open Complementation MatrixL2 Averaging OneVector Quadratic Displacement

variable {F G : Type*} [Fintype F] [Group G]
local notation "D" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (D →L[ℂ] D)
local notation "L₂" => lp (fun _ : G × (F × F) => ℂ) 2

/-- The coefficient map is bounded for the operator norm on the source. -/
noncomputable def coeffCLM : M →L[ℝ] L₂ :=
  coeffLinear.mkContinuous (Real.sqrt (Fintype.card F)) fun A => by
    change ‖coeff A‖ ≤ _
    have h := Real.le_sqrt_of_sq_le (norm_coeff_sq_le A)
    rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg A)] at h

theorem coeffCLM_apply (A : M) : coeffCLM A = coeff A := rfl

theorem continuous_coeff : Continuous (coeff (F := F) (G := G)) :=
  (coeffCLM (F := F) (G := G)).continuous

variable {ψ : G → ℝ} {B K : ℝ}

noncomputable def testMap (hb : ∀ g, ψ g ≤ B) : M →L[ℝ] L₂ :=
  (sqrtDiagonal (fun p : G × (F × F) => hb p.1)).comp coeffCLM

theorem norm_testMap_sq (hp : ∀ g, 0 ≤ ψ g) (hb : ∀ g, ψ g ≤ B) (A : M) :
    ‖testMap hb A‖ ^ 2 = ∑' g, ψ g * mass (coeff A) g := by
  have h := summable_energy (fun p : G × (F × F) => hp p.1) (fun p => hb p.1) (coeff A)
  rw [testMap, ContinuousLinearMap.comp_apply, coeffCLM_apply,
    ← energy_eq_norm_sq (fun p : G × (F × F) => hp p.1), energy, h.tsum_prod]
  simp only [tsum_fintype, mass, Finset.mul_sum]

/-- The bound on the n-th test has coefficient (n+1)/2 because the indexing starts at zero. -/
theorem average_energy (X : ℕ → M) (hs : Summable fun n => weight n • X n)
    (hp : ∀ g, 0 ≤ ψ g) (hb : ∀ g, ψ g ≤ B)
    (bound : ∀ n : ℕ, (∑' g, ψ g * mass (coeff (X n)) g) ≤ ((n : ℝ) + 1) * K / 2) :
    (∑' g, ψ g * mass (coeff (∑' n, weight n • X n)) g) ≤ K := by
  have hv : ∀ n : ℕ, ‖testMap hb (X n)‖ ^ 2 ≤ ((n : ℝ) + 1) * K / 2 := fun n => by
    rw [norm_testMap_sq hp hb]
    exact bound n
  have ht : HasSum (fun n => weight n • testMap hb (X n))
      (testMap hb (∑' n, weight n • X n)) := by
    simpa only [Function.comp_def, map_smul] using
      hs.hasSum.map (testMap hb) (testMap hb).continuous
  rw [← norm_testMap_sq hp hb, ← ht.tsum_eq]
  exact (average_budget (fun n => testMap hb (X n)) K hv).2

/-- The estimate in particular holds for every squared displacement function. -/
theorem average_test (X : ℕ → M) (hs : Summable fun n => weight n • X n)
    (ht : IsTest ψ)
    (bound : ∀ n : ℕ, (∑' g, ψ g * mass (coeff (X n)) g) ≤ ((n : ℝ) + 1) * K / 2) :
    (∑' g, ψ g * mass (coeff (∑' n, weight n • X n)) g) ≤ K := by
  obtain ⟨hp, _, hb⟩ := bounds ht
  exact average_energy X hs hp hb bound

/-- Simultaneous tests in the form used for the generating set S. -/
theorem average_all (S : Finset G) (X : ℕ → M) (hs : Summable fun n => weight n • X n)
    (bound : ∀ n : ℕ, ∀ ψ : G → ℝ, IsTest ψ →
      (∑' g, ψ g * mass (coeff (X n)) g) ≤ ((n : ℝ) + 1) * K / 2 * ∑ g ∈ S, ψ g) :
    ∀ ψ : G → ℝ, IsTest ψ →
      (∑' g, ψ g * mass (coeff (∑' n, weight n • X n)) g) ≤ K * ∑ g ∈ S, ψ g := by
  intro ψ ht
  apply average_test X hs ht
  intro n
  exact (bound n ψ ht).trans_eq (by ring)

end Microstates.AverageEnergy
