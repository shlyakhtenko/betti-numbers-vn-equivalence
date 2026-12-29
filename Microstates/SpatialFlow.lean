import Microstates.DenseImplementation
import Microstates.StageDensity
import Microstates.RegularAutomorphism

namespace Microstates.SpatialFlow
open CanonicalTrace StageDensity CStarAbsorption Complementation
open scoped ComplexOrder
noncomputable section
variable {G A : Type*} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "H" => GroupHilbert G
variable (i : A →⋆ₐ[ℂ] (groupVonNeumannAlgebra G).toStarSubalgebra)
    (ht : ∀ x, groupVectorFunctional (i x).val = τ.positiveMap x)
    (hg : ∀ g, ∃ x, i x = (regular G g).val)

def orbit : A →ₗ[ℂ] H := column.comp i.toLinearMap

omit [PartialOrder A] [StarOrderedRing A] in
include hg in
theorem total : DenseRange (orbit i) := by
  have h : (LinearMap.range (orbit i)).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← groupDelta_dense_span G]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,hx⟩ := hg g
    exact ⟨x,show column (i x) = _ by rw [hx,on_group]⟩
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h

omit [StarOrderedRing A] in
include ht in
theorem pairing (x y : A) :
    inner ℂ (orbit i x) (orbit i y) = τ.positiveMap (star x*y) := by
  rw [← ht,map_mul,map_star]
  exact (groupVectorFunctional_star_mul (i x).val (i y).val).symm

include ht hg in
theorem spatial (f : A ≃⋆ₐ[ℂ] A) (hf : ∀ a, τ.positiveMap (f a) = τ.positiveMap a) :
    ∃ e : H ≃ₗᵢ[ℂ] H, e (groupDelta 1) = groupDelta 1 ∧
      ∀ x, e.conjStarAlgEquiv (i x).val = (i (f x)).val := by
  have inj : Function.Injective (orbit i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply τ.faithful
    rw [← pairing τ i ht,hx,inner_zero_left]
  have norm (x : A) : ‖orbit i (f x)‖ = ‖orbit i x‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) (orbit i x),
      pairing τ i ht, pairing τ i ht,← map_star,← map_mul,hf]
  obtain ⟨e,he⟩ := DenseImplementation.implement (orbit i) inj (total i hg)
    f.toAlgEquiv.toLinearEquiv norm
  change ∀ x, e (orbit i x) = orbit i (f x) at he
  have one : orbit i 1 = groupDelta 1 := by
    change column (i 1) = _
    rw [map_one]
    rfl
  refine ⟨e,by rw [← one,he,map_one],?_⟩
  intro x
  have h : e.toContinuousLinearEquiv.toContinuousLinearMap.comp (i x).val =
      (i (f x)).val.comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hD : Dense (Set.range (orbit i)) := total i hg
    apply ContinuousLinearMap.ext_on (s := Set.range (orbit i)) (hD.mono Submodule.subset_span)
    rintro _ ⟨y,rfl⟩
    have m (a b : A) : (i a).val (orbit i b) = orbit i (a*b) := by
      rw [orbit,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply,map_mul]
      rfl
    change e ((i x).val (orbit i y)) = (i (f x)).val (e (orbit i y))
    rw [m,he,he,m,map_mul]
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  change e ((i x).val (e.symm (e y))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact DFunLike.congr_fun h y

set_option maxHeartbeats 900000 in
include ht hg in
theorem extend (f : A ≃⋆ₐ[ℂ] A) (hf : ∀ a, τ.positiveMap (f a) = τ.positiveMap a) :
    ∃ θ : (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ] (groupVonNeumannAlgebra G).toStarSubalgebra,
      (∀ x, groupVectorFunctional (θ x).val = groupVectorFunctional x.val) ∧
      ∀ a, θ (i a) = i (f a) := by
  obtain ⟨e,h,he⟩ := spatial τ i ht hg f hf
  let M := groupVonNeumannAlgebra G
  have ha (g : G) : e.conjStarAlgEquiv (leftRegularOperator g) ∈ M := by
    obtain ⟨a,ea⟩ := hg g
    have r := he a
    rw [ea] at r
    change e.conjStarAlgEquiv (regular G g).val.val ∈ M
    rw [r]
    exact (i _).property
  have hb (g : G) : e.symm.conjStarAlgEquiv (leftRegularOperator g) ∈ M := by
    obtain ⟨a,ea⟩ := hg g
    have r := he (f.symm a)
    rw [f.apply_symm_apply,ea] at r
    change e.conjStarAlgEquiv.symm (regular G g).val.val ∈ M
    rw [← r,StarAlgEquiv.symm_apply_apply]
    exact (i _).property
  let ψ := ((RegularExtension.asHom e.conjStarAlgEquiv).comp M.toStarSubalgebra.subtype).codRestrict M.toStarSubalgebra
    (fun x => RegularExtension.forward e M ha x.property)
  have inj : Function.Injective ψ :=
    fun _ _ k => Subtype.ext (e.conjStarAlgEquiv.injective (congrArg Subtype.val k))
  have surj : Function.Surjective ψ := by
    intro x
    exact ⟨⟨_,RegularExtension.forward e.symm M hb x.property⟩,Subtype.ext (e.conjStarAlgEquiv.apply_symm_apply x.val)⟩
  refine ⟨StarAlgEquiv.ofBijective ψ ⟨inj,surj⟩,?_,fun a => Subtype.ext (he a)⟩
  intro x
  change inner ℂ (groupDelta (1 : G)) (e (x.val (e.symm (groupDelta 1)))) = _
  rw [← h,LinearIsometryEquiv.symm_apply_apply,e.inner_map_map]
  rfl

end
end Microstates.SpatialFlow
