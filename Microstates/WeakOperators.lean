import Microstates.WeakCompact
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! Compactness of the contraction ball of a concrete von Neumann algebra,
viewed as the space of all its weak orbits. -/
namespace Microstates.WeakOperators

open Metric Set
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "B" => (H →L[ℂ] H)
local notation "W" => WeakSpace ℝ H

def orbit (T : B) (x : H) : W := toWeakSpace ℝ H (T x)

def weakMap (T : H →L[ℝ] H) (x : W) : W :=
  toWeakSpace ℝ H (T ((toWeakSpace ℝ H).symm x))

omit [CompleteSpace H] in
theorem weak_continuous (T : H →L[ℝ] H) : Continuous (weakMap T) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ H).flip
  intro φ
  exact WeakBilin.eval_continuous (topDualPairing ℝ H).flip (φ.comp T)

def contractions (M : VonNeumannAlgebra H) : Set (H → W) :=
  orbit '' {T : B | T ∈ M ∧ ‖T‖ ≤ 1}

theorem description (M : VonNeumannAlgebra H) :
    contractions M = {f : H → W |
      (∀ x, f x ∈ toWeakSpace ℝ H '' closedBall (0 : H) ‖x‖) ∧
      (∀ x y, f (x + y) = f x + f y) ∧
      (∀ (z : ℂ) x, f (z • x) = weakMap ((z • (ContinuousLinearMap.id ℂ H)).restrictScalars ℝ) (f x)) ∧
      (∀ T ∈ M.commutant, ∀ x, f (T x) = weakMap (T.restrictScalars ℝ) (f x))} := by
  ext f
  constructor
  · rintro ⟨T, ⟨hT,hb⟩,rfl⟩
    refine ⟨fun x => ⟨T x, ?_, rfl⟩, fun x y => ?_, fun z x => ?_, fun U hU x => ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact (T.le_of_opNorm_le hb x).trans_eq (one_mul _)
    · simp [orbit]
    · simp [orbit, weakMap]
    · exact congrArg (toWeakSpace ℝ H) (congrArg (fun L : B => L x)
        ((VonNeumannAlgebra.mem_commutant_iff.mp hU) T hT))
  · rintro ⟨hb,ha,hs,hc⟩
    let L : H →ₗ[ℂ] H :=
      { toFun := fun x => (toWeakSpace ℝ H).symm (f x)
        map_add' := fun x y => by rw [ha, map_add]
        map_smul' := fun z x => by rw [hs]; rfl }
    have hl (x : H) : ‖L x‖ ≤ 1 * ‖x‖ := by
      obtain ⟨y,hy,he⟩ := hb x
      change ‖(toWeakSpace ℝ H).symm (f x)‖ ≤ _
      simpa [← he, mem_closedBall] using hy
    let T := L.mkContinuous 1 hl
    refine ⟨T, ⟨?_, L.mkContinuous_norm_le zero_le_one hl⟩, rfl⟩
    rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
    intro U hU
    exact ContinuousLinearMap.ext fun x => congrArg (toWeakSpace ℝ H).symm (hc U hU x).symm

set_option maxHeartbeats 650000 in
theorem compact (M : VonNeumannAlgebra H) : IsCompact (contractions M) := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  have hb (x : H) : IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) ‖x‖) :=
    WeakCompact.weak_compact (S := closedBall (0 : H) ‖x‖) isBounded_closedBall isClosed_closedBall
      (convex_closedBall _ _)
  rw [description]
  refine (isCompact_univ_pi hb).of_isClosed_subset ?_ (fun f hf i _ => hf.1 i)
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun x => (hb x).isClosed.preimage
      (continuous_apply x)) (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun z => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) ((weak_continuous _).comp (continuous_apply x))
  · exact isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply _) ((weak_continuous _).comp (continuous_apply x))

end
end Microstates.WeakOperators
