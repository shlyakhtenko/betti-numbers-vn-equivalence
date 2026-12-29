import Microstates.VectorWeight
import Microstates.StripSeparation

namespace Microstates.StripWeight
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  ContinuousLinearMap VectorWeight
open scoped InnerProductSpace ENNReal
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
set_option maxHeartbeats 900000

def trace (T : Op) := weight (vector a b) T

theorem compress (T : Op) (m n : ℕ) :
    value (vector a b m) (diag a (b.meas n)*T*diag a (b.meas n)) =
      value (vector a b (min n m)) T := by
  have e : diag a (b.meas n) (vector a b m) = vector a b (min n m) := by
    rcases le_total n m with h|h
    · rw [min_eq_left h,nested _ _ h]
    rw [min_eq_right h,← nested a b h,← mul_apply,StripRegular.inter]
    have he : b.S n ∩ b.S m = b.S m := Set.inter_eq_self_of_subset_right (b.mono h)
    have hq : diag a ((b.meas n).inter (b.meas m)) = diag a (b.meas m) := by
      congr 1
    rw [hq]
  rw [value,value,mul_apply,mul_apply,← adjoint_inner_left,← star_eq_adjoint,
    (projection a (b.meas n)).isSelfAdjoint.star_eq,e]

theorem increasing {T : Op} (ht : T ∈ algebra a) (hp : 0 ≤ T) :
    Monotone (fun n => value (vector a b n) T) := by
  intro i j h
  have hc : Commute (diag a (b.meas i)) T := by
    rw [StripCrossed.central]
    exact constant a _ ht
  have hw := VectorWeight.mono (vector a b j) (compression hp (projection a _) hc)
  rwa [compress,min_eq_left h] at hw

theorem sum {T U : Op} (ht : T ∈ algebra a) (hu : U ∈ algebra a) (hp : 0 ≤ T) (hq : 0 ≤ U) :
    trace a b (T+U) = trace a b T + trace a b U := by
  unfold trace weight
  rw [ENNReal.iSup_add_iSup_of_monotone (increasing a b ht hp) (increasing a b hu hq)]
  exact iSup_congr fun _ => VectorWeight.add _ hp hq

theorem swap {T : Op} (ht : T ∈ algebra a) :
    trace a b (star T*T) = trace a b (T*star T) :=
  iSup_congr fun n => congrArg (fun z : ℂ => ENNReal.ofReal z.re)
    (cycle a b n (star_mem ht) ht)

theorem faithful {T : Op} (ht : T ∈ algebra a) (hp : 0 ≤ T) (h : trace a b T = 0) : T = 0 := by
  refine StripSeparation.faithful a b ht hp (fun n => le_antisymm ?_ (positive _ hp))
  apply ENNReal.ofReal_eq_zero.mp
  exact le_bot_iff.mp ((le_iSup (fun k => value (vector a b k) T) n).trans h.le)

theorem finite {T : Op} (ht : T ∈ algebra a) (hp : 0 ≤ T) (n : ℕ) :
    trace a b (diag a (b.meas n)*T*diag a (b.meas n)) = value (vector a b n) T := by
  apply le_antisymm
  · apply iSup_le
    intro m
    rw [compress]
    exact increasing a b ht hp (min_le_left _ _)
  · exact le_iSup_of_le n (by rw [compress,min_self])

end
end Microstates.StripWeight
