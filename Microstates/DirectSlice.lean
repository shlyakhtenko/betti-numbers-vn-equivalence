import Microstates.SubgroupCopy

/-! Slice a group operator on D × G at any coordinate in D. -/
namespace Microstates.DirectSlice
open Complementation StageIdentification StageDensity CanonicalTrace
  CosetFibres RegularCopy Fubini
open scoped Classical
noncomputable section
variable {D G : Type} [Group D] [Group G]
abbrev facet (D G : Type) := equiv (Equiv.prodComm G D)

omit [Group G] in
theorem unitVector (g : G) :
    facet D G (lp.single 2 1 (groupDelta g)) = groupDelta (1,g) := by
  apply lp.ext
  funext z
  rcases z with ⟨d,h⟩
  change (lp.single 2 (1 : D) (groupDelta g) : Fibres D G) d h = groupDelta (1,g) (d,h)
  by_cases hd : d = 1
  · subst d
    by_cases hh : h = g
    · subst h; simp [groupDelta_eq_single]
    · simp [groupDelta_eq_single,hh]
  · simp [groupDelta_eq_single,hd,Pi.single_eq_of_ne]; rfl

def extract (X : Alg (D × G)) (d : D) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  (lp.evalCLM ℂ (fun _ : D => GroupHilbert G) 2 d).comp
    ((facet D G).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (X.val.comp ((facet D G).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (lp.singleContinuousLinearMap ℂ (fun _ : D => GroupHilbert G) 2 1))))

theorem extract_apply (X : Alg (D × G)) (d : D) (g h : G) :
    extract X d (groupDelta g) h = X.val (groupDelta (1,g)) (d,h) := by
  change X.val (facet D G (lp.single 2 1 (groupDelta g))) (d,h) = _
  rw [unitVector]

theorem belongs (X : Alg (D × G)) (d : D) : extract X d ∈ groupVonNeumannAlgebra G := by
  apply RightCommutant.mem_iff_delta.mpr
  intro g
  apply lp.ext
  funext h
  rw [rightRegular_apply,extract_apply,extract_apply,groupVonNeumann_apply_delta X.property (1,g),
    rightRegular_apply]
  simp; rfl

def piece (X : Alg (D × G)) (d : D) : Alg G := ⟨extract X d,belongs X d⟩

theorem read (X : Alg (D × G)) (d : D) (g : G) :
    column (piece X d) g = column X (d,g) := extract_apply X d 1 g

theorem embed (D G : Type) [Group D] [Group G] :
    ∃ θ : Alg G →⋆ₐ[ℂ] Alg (D × G),
      (∀ g, θ (regular G g).val = (regular (D × G) (1,g)).val) ∧
      ∀ X d g, column (θ X) (d,g) = if d = 1 then column X g else 0 := by
  have eq := SubgroupCopy.intertwine (MonoidHom.inr D G) (Equiv.prodComm G D)
    (fun g k d => by simp)
  have mem (g : G) : regularMap (facet D G) (leftRegularOperator g) ∈
      groupVonNeumannAlgebra (D × G) := by
    rw [facet,eq]
    exact leftRegularOperator_mem_groupVonNeumann _
  refine ⟨RegularCopy.embedding _ mem,fun g => Subtype.ext (eq g),?_⟩
  intro X d g
  have he : (facet D G).symm (groupDelta 1) = lp.single 2 1 (groupDelta 1) :=
    (facet D G).symm_apply_eq.mpr (unitVector 1).symm
  change regularMap (facet D G) X.val (groupDelta 1) (d,g) = _
  rw [copy_apply,he,Amplification.single]
  change (lp.single 2 1 (column X) : Fibres D G) d g = _
  by_cases hd : d = 1
  · subst d; simp
  · simp [hd,Pi.single_eq_of_ne]; rfl

end
end Microstates.DirectSlice
