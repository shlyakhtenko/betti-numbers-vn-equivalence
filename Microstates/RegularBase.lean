import Microstates.RingDensity

namespace Microstates.RegularBase
open WordAAP RingDensity CanonicalTrace CStarAbsorption Complementation StageDensity
open scoped ComplexOrder
noncomputable section
variable {D G L : Type*} [Group D] [Group G] [Group L]
local notation "H" => GroupHilbert D
local instance (W : VonNeumannAlgebra (GroupHilbert D)) :
    IsClosed (W.toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) := vonNeumann_norm_isClosed W
local instance (W : VonNeumannAlgebra (GroupHilbert D)) : StarOrderedRing W.toStarSubalgebra :=
  vonNeumannStarOrderedRing W

variable (v : G →* unitary (groupVonNeumannAlgebra D).toStarSubalgebra)

def part := (closureOf v).toStarSubalgebra.comap (groupVonNeumannAlgebra D).toStarSubalgebra.subtype

theorem mem (g : G) : (v g).val ∈ part v := by
  apply (operatorBicommutant_membership ((ring v).map (groupVonNeumannAlgebra D).toStarSubalgebra.subtype) (v g).val.val).mpr
  intro T h
  exact (h _ ⟨(v g).val,StarAlgebra.subset_adjoin ℂ (Set.range (fun g => (v g).val)) ⟨g,rfl⟩,rfl⟩).symm

theorem mono (f : L →* G) : closureOf (v.comp f) ≤ closureOf v := by
  have hs : ring (v.comp f) ≤ ring v := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact StarAlgebra.subset_adjoin ℂ (Set.range (fun g => (v g).val)) ⟨f g,rfl⟩
  intro T hT
  apply (operatorBicommutant_membership ((ring v).map (groupVonNeumannAlgebra D).toStarSubalgebra.subtype) T).mpr
  have h := (operatorBicommutant_membership ((ring (v.comp f)).map (groupVonNeumannAlgebra D).toStarSubalgebra.subtype) T).mp hT
  intro B hB
  apply h B
  rintro _ ⟨a,ha,rfl⟩
  exact hB _ ⟨a,hs ha,rfl⟩

theorem total (D : Type*) [Group D] : denseIn (state D) (regular D) Set.univ := by
  intro x _ ε he
  obtain ⟨a,ha⟩ := (StageDensity.dense D).exists_dist_lt (column x) he
  exact ⟨a,(gap_column _ _).trans_lt ha⟩

theorem separableSpace (D : Type*) [Group D] [Countable D] :
    TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState (state D))) :=
  StageDensity.separable (state D) _ (StageDensity.transfer (state D) (G := D)
    StarAlgEquiv.refl (fun _ => rfl))

end
end Microstates.RegularBase
