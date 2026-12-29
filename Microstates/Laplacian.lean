import Microstates.Maximal
import Microstates.VectorOrder
import Microstates.Transfer

/-! The Laplacians of §2.2 are norm-convergent sums in the maximal group
C*-algebra. In each coordinate the vector estimate implies operator order. -/
namespace Microstates.Laplacian

open Maximal Displacement
open scoped ENNReal Microstates.ProductOrder
noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

universe u
variable {G : Type u} [Group G]

def diff (g : G) : ↥(full G) :=
  star (1 - unitaryRep g) * (1 - unitaryRep g)

def weighted (μ : G → ℝ) : ↥(full G) := ∑' g, μ g • diff g

def generators (F : Finset G) : ↥(full G) := ∑ g ∈ F, diff g

theorem norm_le (g : G) : ‖diff g‖ ≤ 4 := by
  have h := norm_sub_le (1 : ↥(full G)) (unitaryRep g)
  rw [norm_one, CStarRing.norm_of_mem_unitary (unitaryRep_mem_unitary g)] at h
  rw [diff, CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg (1 - unitaryRep g)]

theorem summable {μ : G → ℝ} (hs : Summable μ) :
    Summable (fun g => μ g • diff g) := by
  apply Summable.of_norm_bounded (hs.norm.mul_right 4)
  intro g
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_le g) (norm_nonneg _)

def coord (i : Rep G) : ↥(full G) →L[ℝ] Op i where
  toFun := eval i
  map_add' := map_add _
  map_smul' _ _ := rfl
  cont := (lp.evalCLM ℂ Op ∞ i).continuous.comp continuous_subtype_val

theorem coord_diff (i : Rep G) (g : G) :
    coord i (diff g) = VectorOrder.diff (fun h => (i.ρ h : Op i)) g := rfl

theorem eval_sum (i : Rep G) {μ : G → ℝ} (hs : Summable μ) :
    HasSum (fun g => μ g • VectorOrder.diff (fun h => (i.ρ h : Op i)) g)
      (eval i (weighted μ)) := by
  have h := (coord i).hasSum (summable hs).hasSum
  simp only [map_smul, coord_diff] at h
  exact h

theorem eval_fin (i : Rep G) (K : ℝ) (F : Finset G) :
    eval i (K • generators F) =
      K • ∑ g ∈ F, VectorOrder.diff (fun h => (i.ρ h : Op i)) g := by
  change coord i (K • generators F) = _
  simp only [map_smul, generators, map_sum, coord_diff]

/-- Recover operator order in the closed star subalgebra from real tests. -/
theorem of_tests {μ : G → ℝ} (hs : Summable μ) {K : ℝ} {F : Finset G}
    (ht : ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * μ g) ≤ K * ∑ h ∈ F, ψ h) :
    weighted μ ≤ K • generators F := by
  apply Maximal.le_iff.mpr
  intro i
  rw [eval_fin, ← (eval_sum i hs).tsum_eq]
  apply VectorOrder.le_of_forall i.ρ _ (fun _ _ => rfl) _ _ _ (eval_sum i hs).summable
  intro x
  letI := InnerProductSpace.complexToReal (G := i.H)
  have h := ht (fun g => ‖i.ρ g x - x‖ ^ 2) ⟨i.H, inferInstance, inferInstance, inferInstance,
    Transfer.realAction i.ρ, x, fun _ => rfl⟩
  exact le_trans (le_of_eq (tsum_congr fun g => mul_comm _ _)) h

variable {I : Type*} [Fintype I]
local notation "V" => lp (fun _ : G × I => ℂ) 2

/-- Lemma 2.4, expressed in the coefficient Hilbert space. -/
theorem simultaneous (F : Finset G) (K : ℝ) {C : Set V}
    (hc : IsCompact (toWeakSpace ℝ V '' C)) (hcv : Convex ℝ C)
    (ht : ∀ ψ : G → ℝ, IsTest ψ → ∃ x ∈ C,
      (∑' g, ψ g * OneVector.mass x g) ≤ K * ∑ h ∈ F, ψ h) :
    ∃ x ∈ C, weighted (OneVector.mass x) ≤ K • generators F := by
  obtain ⟨x,hx,he⟩ := OneVector.simultaneous F K hc hcv ht
  exact ⟨x,hx,of_tests (Transfer.mass_summable x) he⟩

end
end Microstates.Laplacian
