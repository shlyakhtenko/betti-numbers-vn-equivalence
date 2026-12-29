import Microstates.WordAAP
import CStarAbsorption.BicommutantVectorApproximation
import CStarAbsorption.CAAPToVectorAAP

namespace Microstates.RingDensity
open WordAAP StageTests CanonicalTrace CStarAbsorption Complementation
open scoped ComplexOrder
noncomputable section
variable {A G : Type*} [Group G] [CStarAlgebra A] (u : G →* unitary A)

def ring := StarAlgebra.adjoin ℂ (Set.range (fun g => (u g).val))

theorem span :
    (ring u).toSubalgebra.toSubmodule = Submodule.span ℂ (Set.range (fun g => (u g).val)) := by
  let d : G →* A := (unitary A).subtype.comp u
  have hs : star (Set.range d) ⊆ Set.range d := by
    intro x hx
    change star x ∈ Set.range d at hx
    obtain ⟨g,hg⟩ := hx
    have e : star (d g) = d g⁻¹ := by
      change star (u g).val = (u g⁻¹).val
      rw [map_inv]; rfl
    exact ⟨g⁻¹,by rw [← e,hg,star_star]⟩
  unfold ring
  rw [StarAlgebra.adjoin_eq_span]
  change Submodule.span ℂ (↑(Submonoid.closure (Set.range d ∪ star (Set.range d))) : Set A) = _
  rw [Set.union_eq_self_of_subset_right hs,← MonoidHom.coe_mrange,Submonoid.closure_eq]
  rfl

theorem expansion {x : A} (hx : x ∈ ring u) : ∃ c, eval u c = x := by
  change x ∈ (ring u).toSubalgebra.toSubmodule at hx
  rw [span,← Finsupp.range_linearCombination] at hx
  obtain ⟨c,rfl⟩ := hx
  exact ⟨c,by rw [Finsupp.linearCombination_apply]; rfl⟩

variable {D : Type*} [Group D]
local notation "H" => GroupHilbert D
local notation "M" => groupVonNeumannAlgebra D
local instance : IsClosed ((groupVonNeumannAlgebra D).toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed M
local instance : StarOrderedRing (groupVonNeumannAlgebra D).toStarSubalgebra :=
  vonNeumannStarOrderedRing M

def closureOf (v : G →* unitary (groupVonNeumannAlgebra D).toStarSubalgebra) :=
  operatorBicommutant ((ring v).map (groupVonNeumannAlgebra D).toStarSubalgebra.subtype)

open ThreeSteps StageDensity
set_option maxHeartbeats 1800000 in
theorem gap_column (a b : (groupVonNeumannAlgebra D).toStarSubalgebra) :
    gap (state D) a b = dist (column b) (column a) := by
  rw [dist_comm,← distance (state D) (G := D) StarAlgEquiv.refl (fun _ => rfl),
    dist_eq_norm,← map_sub]
  rfl

set_option maxHeartbeats 1200000 in
theorem dense (v : G →* unitary (groupVonNeumannAlgebra D).toStarSubalgebra) :
    denseIn (state D) v ((closureOf v).toStarSubalgebra.comap
      (groupVonNeumannAlgebra D).toStarSubalgebra.subtype) := by
  intro x hx ε he
  let ρ := (groupVonNeumannAlgebra D).toStarSubalgebra.subtype
  have h := (operatorBicommutant_membership ((ring v).map ρ) x.val).mp hx
  obtain ⟨a,ha,e⟩ := represented_bicommutant_vector_approximation ρ (ring v)
    (groupDelta 1) x.val h ε he
  obtain ⟨c,rfl⟩ := expansion v ha
  refine ⟨c,?_⟩
  rw [gap_column,dist_eq_norm,← map_sub]
  exact e

end
end Microstates.RingDensity
