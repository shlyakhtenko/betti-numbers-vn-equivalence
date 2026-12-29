import Microstates.SubgroupCopy
import Microstates.RegularBase

namespace Microstates.CopyDensity
open CStarAbsorption Complementation StageIdentification StageDensity CanonicalTrace
  WordAAP StageTests ThreeSteps
open scoped ComplexOrder Classical
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) (θ : Alg G →⋆ₐ[ℂ] A)

set_option maxHeartbeats 1200000
def liftUnits {C : Type} [CStarAlgebra C] (θ : C →⋆ₐ[ℂ] A) (u : G →* unitary C) :
    G →* unitary A where
  toFun g := ⟨θ (u g).val,by
    constructor
    · rw [← map_star,← map_mul,(u g).property.1,map_one]
    · rw [← map_star,← map_mul,(u g).property.2,map_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)

def units : G →* unitary A := liftUnits θ (regular G)

theorem gap_eq (ht : ∀ a, τ.positiveMap (θ a) = groupVectorFunctional a.val)
    (a b : Alg G) : gap τ (θ a) (θ b) = dist (column a) (column b) := by
  rw [gap,dist_eq_norm,← map_sub,← map_sub]
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  change Real.sqrt (τ.positiveMap (star (θ (a-b)) * θ (a-b))).re = _
  rw [← map_star,← map_mul,ht]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) (groupVectorFunctional_star_mul (a-b).val (a-b).val)

theorem total (ht : ∀ a, τ.positiveMap (θ a) = groupVectorFunctional a.val)
    {S : Set A} (hs : S ⊆ Set.range θ) : denseIn τ (units θ) S := by
  intro x hx ε he
  obtain ⟨a,rfl⟩ := hs hx
  obtain ⟨c,hc⟩ := (StageDensity.dense G).exists_dist_lt (column a) he
  have eq : eval (units θ) c = θ (eval (regular G) c) := by
    simp only [eval,Finsupp.sum,map_sum,map_smul]
    rfl
  refine ⟨c,?_⟩
  rw [eq,gap_eq τ θ ht,dist_comm]
  exact hc

omit [StarOrderedRing A] in
theorem character (ht : ∀ a, τ.positiveMap (θ a) = groupVectorFunctional a.val)
    (x : G) (hx : x ≠ 1) : τ.positiveMap (units θ x).val = 0 := by
  change τ.positiveMap (θ (regular G x).val) = 0
  rw [ht]
  exact groupVectorFunctional_regular_of_ne hx

end
end Microstates.CopyDensity
