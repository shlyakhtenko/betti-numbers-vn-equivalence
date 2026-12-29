import Microstates.Displacement
import Microstates.Quadratic

/-! The simultaneous vector estimate of Lemma 2.4 on the coefficient Hilbert space. -/
namespace Microstates.OneVector
open Displacement Quadratic
universe u
variable {G : Type u} [Group G] {I : Type*}
local notation "L₂" => lp (fun _ : G × I => ℂ) 2

theorem bounds {ψ : G → ℝ} (ht : IsTest ψ) :
    (∀ g, 0 ≤ ψ g) ∧ ∃ M, ∀ g, ψ g ≤ M := by
  obtain ⟨H, N, P, C, ρ, ξ, h⟩ := ht
  refine ⟨fun g => by rw [h]; exact sq_nonneg _, (‖ξ‖ + ‖ξ‖) ^ 2, fun g => ?_⟩
  rw [h]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_sub_le (ρ g ξ) ξ) _

variable [Fintype I]

/-- Take I to be the product of the two matrix index sets. -/
noncomputable def mass (x : L₂) (g : G) : ℝ := ∑ i, ‖x (g,i)‖ ^ 2

theorem eval_eq {ψ : G → ℝ} (ht : IsTest ψ) (x : L₂) :
    energy (fun p : G × I => ψ p.1) x = ∑' g, ψ g * mass x g := by
  obtain ⟨hp, M, hb⟩ := bounds ht
  have h := summable_energy (fun p : G × I => hp p.1) (fun p => hb p.1) x
  rw [energy, h.tsum_prod]
  simp only [tsum_fintype, mass, Finset.mul_sum]

variable {ι : Type u} [Fintype ι]
omit [Fintype I] in
theorem combine (ψ : ι → G → ℝ) (hψ : ∀ i, IsTest (ψ i)) (w : ι → ℝ) (x : L₂) :
    energy (fun p : G × I => ∑ i, w i * ψ i p.1) x =
      ∑ i, w i * energy (fun p : G × I => ψ i p.1) x := by
  have hs (i : ι) : Summable (fun p : G × I => w i * (ψ i p.1 * ‖x p‖ ^ 2)) := by
    obtain ⟨hp, M, hb⟩ := bounds (hψ i)
    exact (summable_energy (fun p : G × I => hp p.1) (fun p => hb p.1) x).mul_left _
  simp only [energy, Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum (f := fun i (p : G × I) => w i * (ψ i p.1 * ‖x p‖ ^ 2))
    (fun i _ => hs i)]
  simp only [tsum_mul_left]

/-- One candidate for every vector test suffices to obtain a single candidate
for all representations. The weakly compact set C is the same throughout. -/
theorem simultaneous (F : Finset G) (K : ℝ) {C : Set L₂}
    (hc : IsCompact (toWeakSpace ℝ L₂ '' C)) (hcv : Convex ℝ C)
    (ht : ∀ ψ : G → ℝ, IsTest ψ → ∃ x ∈ C, (∑' g, ψ g * mass x g) ≤ K * ∑ h ∈ F, ψ h) :
    ∃ x ∈ C, ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * mass x g) ≤ K * ∑ h ∈ F, ψ h := by
  let T := {ψ : G → ℝ // IsTest ψ}
  let f := fun i : T => energy (fun p : G × I => i.val p.1)
  let b := fun i : T => K * ∑ h ∈ F, i.val h
  have hconv (i : T) : ConvexOn ℝ C (f i) := by
    obtain ⟨hp, M, hb⟩ := bounds i.property
    exact convexOn_energy (fun p => hp p.1) (fun p => hb p.1) hcv
  have hct (i : T) : Continuous (f i) := by
    obtain ⟨hp, M, hb⟩ := bounds i.property
    exact continuous_energy (fun p => hp p.1) (fun p => hb p.1)
  suffices hh : ∃ x ∈ C, ∀ i : T, f i x ≤ b i by
    obtain ⟨x, hx, h⟩ := hh
    refine ⟨x, hx, fun ψ hψ => ?_⟩
    rw [← eval_eq hψ]
    exact h ⟨ψ,hψ⟩
  apply VectorTests.simultaneous_le hc hcv f hconv hct b
  intro s w hw
  let ψ : s → G → ℝ := fun i => i.val.val
  have hψ : ∀ i, IsTest (ψ i) := fun i => i.val.property
  have htest := weighted_sum ψ hψ w hw
  obtain ⟨x, hx, h⟩ := ht _ htest
  refine ⟨x,hx,?_⟩
  rw [← eval_eq htest, combine ψ hψ w x, Finset.sum_comm] at h
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change K * (∑ g ∈ F, w i * ψ i g) = w i * (K * ∑ g ∈ F, ψ i g)
  rw [← Finset.mul_sum, mul_left_comm]

end Microstates.OneVector
