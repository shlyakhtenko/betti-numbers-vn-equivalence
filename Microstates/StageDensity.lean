import Microstates.CanonicalTrace

namespace Microstates.StageDensity
open CStarAbsorption Complementation CanonicalTrace
open scoped ComplexOrder Classical
noncomputable section
variable {G : Type*} [Group G]
local instance (V : VonNeumannAlgebra (GroupHilbert G)) :
    IsClosed (V.toStarSubalgebra : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra (GroupHilbert G)) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

def column : (groupVonNeumannAlgebra G).toStarSubalgebra →ₗ[ℂ] GroupHilbert G where
  toFun x := x.val (groupDelta (1 : G))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem on_group (g : G) : column (regular G g).val = groupDelta g := by
  change leftRegular g (groupDelta 1) = _
  rw [leftRegular_delta,mul_one]

theorem on_ring (a : G →₀ ℂ) :
    column (StageTests.eval (regular G) a) = Finsupp.linearCombination ℂ groupDelta a := by
  simp only [StageTests.eval,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,on_group]

theorem dense (G : Type*) [Group G] :
    DenseRange (fun a => column (StageTests.eval (regular G) a)) := by
  simp only [on_ring]
  have h := Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G)
  rw [← Finsupp.range_linearCombination] at h
  exact h

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState B) (θ : (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ] B)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

set_option maxHeartbeats 800000 in
theorem distance (ht : ∀ a, τ.positiveMap (θ a) = groupVectorFunctional a.val)
    (a b : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    dist (J (θ a)) (J (θ b)) = dist (column a) (column b) := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← map_sub]
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  change Real.sqrt (τ.positiveMap (star (θ (a-b)) * θ (a-b))).re = _
  rw [← map_star,← map_mul,ht]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) (groupVectorFunctional_star_mul (a-b).val (a-b).val)

variable {C : Type*} [CStarAlgebra C] (f : C ≃⋆ₐ[ℂ] B) (u : G →* unitary C)

def transport : G →* unitary B where
  toFun g := ⟨f (u g).val,by
    constructor
    · rw [← map_star,← map_mul,(u g).property.1,map_one]
    · rw [← map_star,← map_mul,(u g).property.2,map_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp)

omit [PartialOrder B] [StarOrderedRing B] in
theorem evaluate (a : G →₀ ℂ) :
    StageTests.eval (transport f u) a = f (StageTests.eval u a) := by
  simp only [StageTests.eval,Finsupp.sum,map_sum,map_smul]
  rfl

theorem transfer (ht : ∀ a, τ.positiveMap (θ a) = groupVectorFunctional a.val) :
    DenseRange (fun a => J (StageTests.eval (transport θ (regular G)) a)) := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨y,hy⟩ := (traceHilbertInclusion_dense (faithfulTraceOfState τ)).exists_dist_lt x (half_pos hε)
  obtain ⟨b,rfl⟩ := θ.surjective y
  obtain ⟨a,ha⟩ := (dense G).exists_dist_lt (column b) (half_pos hε)
  refine ⟨_,⟨a,rfl⟩,?_⟩
  simp only [evaluate]
  refine (dist_triangle _ (J (θ b)) _).trans_lt ?_
  rw [distance τ θ ht]
  exact (add_lt_add hy ha).trans_eq (add_halves ε)

theorem separable [Countable G] (π : G →* unitary B)
    (hd : DenseRange (fun a => J (StageTests.eval π a))) :
    TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState τ)) := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  let v := fun g => J (π g).val
  have hs := ((Set.countable_range v).isSeparable.span (R := ℂ)).closure
  apply hs.mono
  intro x _
  refine closure_mono ?_ (hd x)
  rintro _ ⟨a,rfl⟩
  simp only [StageTests.eval,Finsupp.sum,map_sum,map_smul]
  apply Submodule.sum_mem
  intro g _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g (f := v)))

end
end Microstates.StageDensity
