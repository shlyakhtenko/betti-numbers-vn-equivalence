import FreeComplements.Operator.InjectiveProductCutoff
import FreeComplements.Operator.ResolventCutoffBound
import FreeComplements.Operator.RectangularResolvent

/-! Resolvent estimate for the long words of Lemma 5.10. -/
namespace Microstates.AmplifiedRange
open FreeComplements CStarAbsorption Complementation Filter
open scoped Topology ComplexOrder
noncomputable section
variable {G : Type*} [Group G]
local notation "W" => GroupHilbert G
local instance : PartialOrder (W →L[ℂ] W) := ContinuousLinearMap.instLoewnerPartialOrder
local instance : StarOrderedRing (W →L[ℂ] W) := ContinuousLinearMap.instStarOrderedRing

def row (a b : G) (B : W →L[ℂ] W) (m : ℕ) := (amplifyingOperator a b m).comp B

theorem scale (a b : G) (B : W →L[ℂ] W) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) • normalizedAmplifyingSandwich a b (B * star B) m =
      (row a b B m).comp (row a b B m).adjoint := by
  rw [normalizedAmplifyingSandwich,smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hm)),one_smul]
  change _ = (amplifyingOperator a b m * B) * star (amplifyingOperator a b m * B)
  simp only [star_mul,mul_assoc]

theorem decay (a b : G)
    (pair : Function.Injective (FreeGroup.lift (fun j : Bool => cond j a b)))
    (B : W →L[ℂ] W) (mem : B ∈ groupVonNeumannAlgebra G)
    (self : star B = B) (inj : Function.Injective B) :
    Tendsto (fun m => (groupVectorFunctionalCLM G (rectangularResolvent (row a b B m))).re)
      atTop (𝓝 0) := by
  let M := (groupVonNeumannAlgebra G).toStarSubalgebra
  let A : M := ⟨B * star B,M.mul_mem mem (M.star_mem' mem)⟩
  have pos : 0 ≤ A.val := mul_star_self_nonneg B
  have hi : Function.Injective A.val := by
    change Function.Injective ⇑(B * star B)
    rw [self]
    exact inj.comp inj
  have ht := group_resolvent_trace_tendsto_zero_of_small_cutoffs
    (fun m => normalizedAmplifyingSandwich a b A.val m)
    (fun m => normalizedAmplifyingSandwich_nonneg _ _ _ pos m)
    (normalizedAmplifyingSandwich_eventually_small_cutoff a b pair A pos hi)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  change (groupVectorFunctionalCLM G
    (Ring.inverse (1 + (m : ℝ) • normalizedAmplifyingSandwich a b (B * star B) m))).re = _
  rw [scale a b B hm]
  rfl

theorem small (a b : G)
    (pair : Function.Injective (FreeGroup.lift (fun j : Bool => cond j a b)))
    (B : W →L[ℂ] W) (mem : B ∈ groupVonNeumannAlgebra G)
    (self : star B = B) (inj : Function.Injective B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∃ v : W, ‖v‖ < ε ∧ ‖amplifyingOperator a b m (B v) - groupDelta 1‖ < ε := by
  filter_upwards [(decay a b pair B mem self inj).eventually
    (gt_mem_nhds (show 0 < ε^2 by positivity))] with m hm
  let R := row a b B m
  let v := rectangularResolventVector R (groupDelta 1)
  have h : ‖v‖^2 + ‖R v - groupDelta 1‖^2 < ε^2 :=
    (rectangularResolvent_energy R (groupDelta 1)).trans_lt hm
  refine ⟨v,?_,?_⟩
  · nlinarith [sq_nonneg ‖R v - groupDelta 1‖]
  · change ‖R v - groupDelta 1‖ < ε
    nlinarith [sq_nonneg ‖v‖]

end
end Microstates.AmplifiedRange
