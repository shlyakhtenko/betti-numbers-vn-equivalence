import Microstates.ThreeSteps
import CStarAbsorption.TraceGNSSubalgebraOnto

/-! Implement two dense realizations of the same tracial law by a unitary. -/
namespace Microstates.DensePair
open CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {R A B : Type} [Ring R] [StarRing R] [Algebra ℂ R]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (f : R →⋆ₐ[ℂ] A) (g : R →⋆ₐ[ℂ] B)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "K" => traceHilbertInclusion (faithfulTraceOfState σ)

def vectors := (J).comp f.toLinearMap

def DenseImage : Prop := ∀ a ε, 0 < ε → ∃ x, ThreeSteps.gap τ (f x) a < ε

theorem dense (h : DenseImage τ f) : DenseRange (vectors τ f) := by
  have sub : Set.range J ⊆ closure (Set.range (vectors τ f)) := by
    rintro _ ⟨a,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨x,hx⟩ := h a ε he
    refine ⟨J (f x),⟨x,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact hx
  exact fun x => closure_minimal sub isClosed_closure
    (traceHilbertInclusion_dense (faithfulTraceOfState τ) x)

theorem spatial (hf : DenseImage τ f) (hg : DenseImage σ g)
    (ht : ∀ x, τ.positiveMap (f x) = σ.positiveMap (g x)) :
    ∃ e : TraceHilbert (faithfulTraceOfState τ) ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState σ),
      e (J 1) = K 1 ∧ ∀ x,
      e.conjStarAlgEquiv (traceHilbertRepresentation τ (f x)) =
        traceHilbertRepresentation σ (g x) := by
  let u := LinearEquiv.refl ℂ R
  have hn (x : R) : ‖vectors σ g (u x)‖ = ‖vectors τ f x‖ := by
    change ‖K (g x)‖ = ‖J (f x)‖
    rw [@norm_eq_sqrt_re_inner ℂ,@norm_eq_sqrt_re_inner ℂ,
      traceHilbertInclusion_inner,traceHilbertInclusion_inner]
    change Real.sqrt (σ.positiveMap (star (g x)*g x)).re =
      Real.sqrt (τ.positiveMap (star (f x)*f x)).re
    rw [← map_star g,← map_mul g,← map_star f,← map_mul f,ht]
  let e := u.extendOfIsometry (vectors τ f) (vectors σ g) (dense τ f hf) (dense σ g hg) hn
  have he (x : R) : e (J (f x)) = K (g x) :=
    u.extendOfIsometry_eq (vectors τ f) (vectors σ g) (dense τ f hf) (dense σ g hg) hn x
  refine ⟨e,by simpa only [map_one] using he 1,?_⟩
  intro x
  have q := (dense τ f hf).equalizer
    (e.continuous.comp (traceHilbertRepresentation τ (f x)).continuous)
    ((traceHilbertRepresentation σ (g x)).continuous.comp e.continuous)
  have a : (fun z => e (traceHilbertRepresentation τ (f x) z)) =
      (fun z => traceHilbertRepresentation σ (g x) (e z)) := by
    apply q
    funext y
    change e (traceHilbertRepresentation τ (f x) (J (f y))) =
      traceHilbertRepresentation σ (g x) (e (J (f y)))
    rw [traceHilbertRepresentation_inclusion,← map_mul f,he,he,
      traceHilbertRepresentation_inclusion,map_mul g]
  ext z
  change e (traceHilbertRepresentation τ (f x) (e.symm z)) =
    traceHilbertRepresentation σ (g x) z
  exact (congrFun a (e.symm z)).trans (congrArg _ (e.apply_symm_apply z))

end
end Microstates.DensePair
