import Microstates.CutLoss

namespace Microstates.ColumnTrace
open Complementation ContinuousLinearMap PartialPolar RangeTrace Rectangular MatrixTrace
  MeasureTheory FieldLimit PolarCovariance
open scoped ENNReal
noncomputable section

variable {G I F Ω : Type*} [Group G] [Fintype I] [Fintype F] [MeasurableSpace Ω]
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

variable [Countable G] (a : CutAction.Data G Ω)
    (D : Ω → PiLp 2 (fun _ : I => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G))

def Covariant : Prop :=
  ∀ g ω x, D (a.act g ω) (diagMap I (rightRegularOperator g) x) =
    diagMap F (rightRegularOperator g) (D ω x)

theorem trace_eq (hd : Covariant a D) (hm : Orbits D) (ha : Orbits (fun ω => adjoint (D ω))) :
    (∫⁻ ω, ENNReal.ofReal (tr (D ω).kerᗮ.starProjection) ∂a.μ) =
      ∫⁻ ω, ENNReal.ofReal (tr (D ω).range.topologicalClosure.starProjection) ∂a.μ := by
  classical
  choose U hu using fun ω => PartialPolar.exists_polar (D ω)
  have hc : ∀ g ω j i k h, entry (U (a.act g ω)) j i (groupDelta h) k =
      entry (U ω) j i (groupDelta (h*g)) (k*g) := by
    intro g ω j i k h
    have hs : diagMap I (rightRegularOperator g)
        (PiLp.single 2 i (groupDelta (h * g))) = PiLp.single 2 i (groupDelta h) := by
      change Reducing.diag (rightRegularOperator g) _ = _
      rw [Reducing.diag_single]
      change (PiLp.single 2 i (rightRegular g (groupDelta (h * g))) : HI) = _
      rw [rightRegular_delta, mul_inv_cancel_right]
    rw [entry_apply, entry_apply, ← hs, intertwine (hu ω) (hu (a.act g ω))
      (diag_unitary I (rightRegularOperator_unitary g))
      (diag_unitary F (rightRegularOperator_unitary g)) (hd g ω)]
    exact rightRegular_apply g k _
  simpa only [fun ω => (hu ω).initial, fun ω => (hu ω).final] using
    MassTransport.lintegral_trace_eq a U
      (CutLoss.measurable_entry (PolarField.orbits_polar hm ha hu)) hc

end
end Microstates.ColumnTrace
