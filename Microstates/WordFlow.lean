import FreeComplements.Analysis.FiniteCoreFlowExistence
import Microstates.FlowComparison

/-! Integrating the finite-support derivation in Lemma 5.10.
The comparison uses a skew-adjoint target s, including zero and i arg(u). -/
namespace Microstates.WordFlow
open CStarAbsorption FreeComplements NormedSpace
open scoped ComplexOrder
noncomputable section
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (τ : FaithfulTracialState C)

def inclusion : C →L[ℝ] TraceHilbert (faithfulTraceOfState τ) :=
  { (traceHilbertInclusion (faithfulTraceOfState τ)).restrictScalars ℝ with
    cont := traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ) }

theorem left_unitary (u : C) (hu : u ∈ unitary C) (x : C) :
    ‖inclusion τ (u*x)‖ = ‖inclusion τ x‖ := by
  have e : star (u*x) * (u*x) = star x * x := by
    rw [star_mul,mul_assoc,← mul_assoc (star u),hu.1,one_mul]
  change ‖traceHilbertInclusion (faithfulTraceOfState τ) (u*x)‖ =
    ‖traceHilbertInclusion (faithfulTraceOfState τ) x‖
  simp only [
    norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner,e]

theorem integrate (S : StarSubalgebra ℂ C)
    (hS : DenseRange S.subtype) (D : S →ₗ[ℂ] S)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (htrace : ∀ a, τ.positiveMap (D a : C) = 0)
    (hfg : ∃ s : Set S, s.Finite ∧ Algebra.adjoin ℂ s = ⊤) :
    ∃ θ : C ≃⋆ₐ[ℂ] C, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
      (∀ x : S, D x = 0 → θ x = x) ∧
      ∀ x s : S, D s = 0 → (s : C) ∈ skewAdjoint C →
        ‖inclusion τ (θ x - exp (s : C) * x)‖ ≤ ‖inclusion τ ((D x : C) - (s : C)*x)‖ := by
  obtain ⟨α,h0,_,_,ht,_,hd,_,_,hf,_⟩ :=
    finiteCoreFlow_exists τ S hS D hD hstar htrace hfg
  refine ⟨α 1,ht 1,fun x hx => hf x hx 1,?_⟩
  intro x s hs hsk
  refine FlowComparison.estimate (inclusion τ) (left_unitary τ) α h0 ?_ x (D x) s hsk
    (hf s hs) (hd x)
  intro t a
  have e : τ.positiveMap (star (α t a) * α t a) = τ.positiveMap (star a * a) := by
    rw [← map_star,← map_mul,ht]
  change ‖traceHilbertInclusion (faithfulTraceOfState τ) (α t a)‖ =
    ‖traceHilbertInclusion (faithfulTraceOfState τ) a‖
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) e

end
end Microstates.WordFlow
