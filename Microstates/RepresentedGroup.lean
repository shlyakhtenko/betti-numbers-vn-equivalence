import Microstates.RegularExtension
import Microstates.WordAAP
import Microstates.StageIdentification

namespace Microstates.RepresentedGroup
open CStarAbsorption Complementation WordAAP StageTests ThreeSteps
open scoped Classical ComplexOrder
noncomputable section
variable {G A : Type*} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (N : StarSubalgebra ℂ A)
    (v : G →* unitary A) (hm : ∀ g, (v g).val ∈ N) (φ : N ≃⋆ₐ[ℂ] A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def subrep : G →* unitary N where
  toFun g := ⟨⟨(v g).val,hm g⟩,Subtype.ext (v g).property.1,Subtype.ext (v g).property.2⟩
  map_one' := Subtype.ext (Subtype.ext (congrArg (fun b : unitary A => (b : A)) (map_one v)))
  map_mul' g h := Subtype.ext (Subtype.ext (congrArg (fun b : unitary A => (b : A)) (map_mul v g h)))

variable [IsClosed (N : Set A)]

def image : G →* unitary A := StageDensity.transport φ (subrep N v hm)

theorem span (hd : denseIn τ v N)
    (ht : ∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val) :
    (Submodule.span ℂ (Set.range (fun g => J (image N v hm φ g).val))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  intro b
  refine closure_minimal ?_ isClosed_closure (traceHilbertInclusion_dense (faithfulTraceOfState τ) b)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := φ.surjective x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨c,hc⟩ := hd y.val y.property ε he
  let z := eval (subrep N v hm) c
  have ez : z.val = eval v c := by
    change N.subtype (eval _ _) = _
    simp only [eval,Finsupp.sum,map_sum,map_smul]
    rfl
  refine ⟨J (φ z),?_,?_⟩
  · change J (φ (eval _ _)) ∈ _
    rw [← StageDensity.evaluate]
    simp only [eval,Finsupp.sum,map_sum,map_smul]
    exact Submodule.sum_mem _ (fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩))
  · rw [dist_comm,dist_eq_norm,← map_sub]
    change ‖J (φ z - φ y)‖ < ε
    rw [← map_sub φ]
    unfold gap at hc
    rw [← ez] at hc
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner,← map_star,← map_mul]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner] at hc
    change Real.sqrt (τ.positiveMap (φ _)).re < ε
    rw [ht]
    exact hc

theorem identify (hd : denseIn τ v N)
    (ht : ∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val)
    (hv : ∀ g, g ≠ 1 → τ.positiveMap (v g).val = 0)
    (onto : Function.Surjective (traceGNSInclusion τ)) :
    ∃ θ : N ≃⋆ₐ[ℂ] (groupVonNeumannAlgebra G).toStarSubalgebra,
      (∀ a, groupVectorFunctional (θ a).val = τ.positiveMap a.val) ∧
      ∀ g, θ ⟨(v g).val,hm g⟩ = (CanonicalTrace.regular G g).val := by
  have tr (g : G) : τ.positiveMap (image N v hm φ g).val = if g = 1 then 1 else 0 :=
    (ht ⟨(v g).val,hm g⟩).trans (by
      change τ.positiveMap (v g).val = _
      by_cases h : g = 1
      · rw [h,if_pos rfl,map_one]; exact τ.normalized
      · rw [if_neg h]; exact hv g h)
  obtain ⟨ψ,hψ,hg⟩ := RegularExtension.extend τ _ onto tr (span τ N v hm φ hd ht)
  exact ⟨φ.trans ψ,fun a => (hψ (φ a)).trans (ht a),fun g => Subtype.ext (hg g)⟩

open StageIdentification CanonicalTrace
variable {D : Type*} [Group D]
local instance : IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance : StarOrderedRing (Alg D) := vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 900000 in
theorem regularIso (N : StarSubalgebra ℂ (Alg D)) [IsClosed (N : Set (Alg D))]
    (v : G →* unitary (Alg D)) (hm : ∀ g, (v g).val ∈ N) (φ : N ≃⋆ₐ[ℂ] Alg D)
    (hd : denseIn (state D) v N)
    (ht : ∀ a, (state D).positiveMap (φ a) = (state D).positiveMap a.val)
    (hv : ∀ g, g ≠ 1 → (state D).positiveMap (v g).val = 0) :
    ∃ p : Iso G D, ∀ g, p.e (regular G g).val = φ ⟨(v g).val,hm g⟩ := by
  have onto := traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra D)
    (state D) (CanonicalTrace.normal D)
  obtain ⟨θ,hθ,hg⟩ := identify (state D) N v hm φ hd ht hv onto
  refine ⟨⟨θ.symm.trans φ,?_⟩,?_⟩
  · intro x
    exact ((ht (θ.symm x)).trans (hθ (θ.symm x)).symm).trans
      (congrArg (fun a : Alg G => groupVectorFunctional a.val) (θ.apply_symm_apply x))
  · intro g
    exact congrArg (fun a : N => φ a)
      ((congrArg θ.symm (hg g).symm).trans (θ.symm_apply_apply _))

end
end Microstates.RepresentedGroup
