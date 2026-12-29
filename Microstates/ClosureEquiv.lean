import Microstates.GraphClosure
import Microstates.DenseExtension

namespace Microstates.ClosureEquiv
open CStarAbsorption GraphClosure DensePair BoundedClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) (S T : StarSubalgebra ℂ A)
local notation "N" => BoundedClosure.algebra τ S
local notation "M" => BoundedClosure.algebra τ T
local notation "μ" => closedStageState τ N
local notation "ν" => closedStageState τ M

def into : S →⋆ₐ[ℂ] N := S.subtype.codRestrict N (fun x => inc τ S x.property)

theorem dense : DenseImage μ (into τ S) := by
  intro a ε he
  obtain ⟨x,hx,hd⟩ := (show a.val ∈ MomentClosure.close τ S from a.property) ε he
  refine ⟨⟨x,hx⟩,?_⟩
  have eq := traceHilbertInclusion_norm_of_traceHom μ τ (BoundedClosure.algebra τ S).subtype
    (fun _ => rfl) (into τ S ⟨x,hx⟩-a)
  exact lt_of_eq_of_lt eq.symm hd

set_option maxHeartbeats 1600000 in
theorem extend (hc : WickLimit.Complete τ) (e : S ≃⋆ₐ[ℂ] T)
    (h : ∀ a : S, τ.positiveMap (e a).val = τ.positiveMap a.val) :
    ∃ θ : N ≃⋆ₐ[ℂ] M, (∀ a : N, τ.positiveMap (θ a).val = τ.positiveMap a.val) ∧
      ∀ a : S, θ (into τ S a) = into τ T (e a) := by
  let g := (into τ T).comp (e : S →⋆ₐ[ℂ] T)
  have hg : DenseImage ν g := by
    intro b ε he
    obtain ⟨y,hy⟩ := dense τ T b ε he
    obtain ⟨a,rfl⟩ := e.surjective y
    exact ⟨a,hy⟩
  exact DenseExtension.extend μ ν (into τ S) g
    (traceGNSInclusion_surjective_of_closed_balls μ (balls τ S hc))
    (traceGNSInclusion_surjective_of_closed_balls ν (balls τ T hc))
    (dense τ S) hg (fun x => (h x).symm)

end
end Microstates.ClosureEquiv
