import Microstates.BrownianOrbit

namespace Microstates.KernelAction
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  BrownianOrbit NoiseKernel WordAAP StageTests MomentClosure BoundedClosure
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000

theorem preserve {A L : Type} [Group L] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) (v : L →* unitary A)
    (hd : denseIn τ v S) (f : A ≃⋆ₐ[ℂ] A) (ht : ∀ x, τ.positiveMap (f x) = τ.positiveMap x)
    (h : ∀ k, f (v k).val ∈ S) {x : A} (hx : x ∈ close τ S) :
    f x ∈ close τ S := by
  have approx {a b : A} {ε : ℝ} (he : ThreeSteps.gap τ a b < ε) :
      ThreeSteps.gap τ (f a) (f b) < ε := by
    unfold ThreeSteps.gap
    rw [← map_sub]
    exact (traceHilbertInclusion_norm_of_traceHom τ τ (f : A →⋆ₐ[ℂ] A) ht (a-b)).trans_lt he
  apply WickJoint.twice τ S
  intro ε he
  obtain ⟨a,ha,ea⟩ := hx ε he
  refine ⟨f a,?_,approx ea⟩
  intro δ hδ
  obtain ⟨c,hc⟩ := hd a ha δ hδ
  refine ⟨f (eval v c),?_,approx hc⟩
  simp only [eval,Finsupp.sum,map_sum,map_smul]
  exact S.sum_mem (fun i _ => S.smul_mem (h i) _)

local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G]

theorem stable (g : G) {x : Alg (H G)} (hx : x ∈ K G) : act G g x ∈ K G := by
  refine preserve (state (H G)) (partK G) (rep G) (RingDensity.dense _) (act G g)
    (BrownianOrbit.trace G g) ?_ hx
  intro k
  let l : (retract G).ker := ⟨base G g * k.val * base G g⁻¹, by
    change retract G _ = 1
    rw [map_mul,map_mul,project,project,show retract G k.val = 1 from k.property,
      mul_one,mul_inv_cancel]⟩
  have e : act G g (rep G k).val = (rep G l).val := by
    rw [formula]
    change _ = (regular (H G) (base G g * k.val * base G g⁻¹)).val
    rw [map_mul,map_mul]
    rfl
  rw [e]
  exact RegularBase.mem (rep G) l

end
end Microstates.KernelAction
