import Microstates.WickLimit
import CStarAbsorption.ClosedStageState
import CStarAbsorption.NormalGNSOnto
import CStarAbsorption.TracialAAPTransport

namespace Microstates.GraphClosure
open CStarAbsorption Filter BoundedClosure MomentClosure
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "N" => BoundedClosure.algebra τ S

scoped instance closed : IsClosed (N : Set A) := by
  have eq : (N : Set A) = J ⁻¹' closure (J '' (S : Set A)) :=
    Set.ext fun _ => BoundedClosure.mem τ S
  rw [eq]
  exact isClosed_closure.preimage
    (traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ))

scoped instance order : StarOrderedRing N := closedStarSubalgebra_starOrderedRing N

local notation "μ" => closedStageState τ N
local notation "K" => traceHilbertInclusion (faithfulTraceOfState μ)

theorem distance (x y : N) : dist (J x.val) (J y.val) = dist (K x) (K y) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact traceHilbertInclusion_norm_of_traceHom μ τ (BoundedClosure.algebra τ S).subtype (fun _ => rfl) (x-y)

theorem balls (hc : WickLimit.Complete τ) (r : ℝ) (hr : 0 ≤ r) :
    IsClosed {x : TraceHilbert (faithfulTraceOfState μ) |
      ∃ a : N, ‖a‖ ≤ r ∧ K a = x} := by
  refine IsSeqClosed.isClosed fun p x hx hp => ?_
  choose a ha hax using hx
  have ca : CauchySeq (fun n => J (a n).val) := by
    rw [Metric.cauchySeq_iff]
    simpa only [distance,hax] using Metric.cauchySeq_iff.mp hp.cauchySeq
  obtain ⟨b,hb,lim⟩ := hc (fun n => (a n).val) r hr ha ca
  have h : Tendsto (fun n => J (a n).val) atTop (𝓝 (J b)) := by
    simpa only [mul_one] using lim 1
  have mem : b ∈ N := (BoundedClosure.mem τ S).mpr (isClosed_closure.mem_of_tendsto h
    (Eventually.of_forall fun n => (BoundedClosure.mem τ S).mp (a n).property))
  let c : N := ⟨b,mem⟩
  have k : Tendsto p atTop (𝓝 (K c)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
    rw [← hax n,← distance]
    exact hn
  exact ⟨c,hb,tendsto_nhds_unique k hp⟩

end
end Microstates.GraphClosure
