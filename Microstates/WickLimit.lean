import Microstates.WickJoint
import CStarAbsorption.TraceGNSBoundedCompleteness
import CStarAbsorption.TraceGNSBoundedApproximation

namespace Microstates.WickLimit
open CStarAbsorption Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "πA" => traceHilbertRepresentation τ

def Complete : Prop :=
  ∀ (f : ℕ → A) (M : ℝ), 0 ≤ M → (∀ n, ‖f n‖ ≤ M) →
    CauchySeq (fun n => J (f n)) →
    ∃ x : A, ‖x‖ ≤ M ∧ ∀ a : A, Tendsto (fun n => J (f n*a)) atTop (𝓝 (J (x*a)))

theorem complete (onto : ∀ a, ∃ b, traceGNSInclusion τ b = a) : Complete τ := by
  intro f M hM hf hc
  have h : CauchySeq (fun n => πA (f n) (J 1)) := by
    simpa only [traceHilbertRepresentation_inclusion, mul_one] using hc
  obtain ⟨S,hS,bound,lim⟩ := traceGNS_bounded_cauchy_limit τ (fun n => πA (f n))
    (fun n => traceHilbertRepresentation_mem_closure τ _) M hM
    (fun n => by rw [traceHilbertRepresentation_norm]; exact hf n) h
  obtain ⟨x,hx⟩ := onto ⟨S,hS⟩
  have e : πA x = S := congrArg Subtype.val hx
  rw [← e, traceHilbertRepresentation_norm] at bound
  refine ⟨x,bound,fun a => ?_⟩
  simpa only [← e,traceHilbertRepresentation_inclusion] using lim (J a)

end
end Microstates.WickLimit
