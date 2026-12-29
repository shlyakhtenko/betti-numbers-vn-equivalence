import Microstates.ScaledVariation
import Microstates.VelocityEndpoint
import Microstates.VelocityNorm

namespace Microstates.FlowLower
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  DimensionLower GroupDimension NoiseLower FreeComplements TracialAction
  Filter Topology DiagonalNoise Laplacian CocycleEstimate
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (q : FreeGroup (Fin m) →* G)

theorem flow (hq : Function.Surjective q) (F : Finset G)
    (hF : Set.range (generatorsOf q) = (F : Set G)) (sym : ∀ g ∈ F, g⁻¹ ∈ F) :
    NoiseFlow.Flow q F := by
  have hgen : Subgroup.closure (F : Set G) = ⊤ := by
    apply top_unique
    intro g hg
    clear hg
    obtain ⟨w, rfl⟩ := hq g
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Subgroup.one_mem _
    | of i => exact Subgroup.subset_closure (hF ▸ Set.mem_range_self i)
    | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  intro c hc ho L hL
  obtain ⟨C,hC,h⟩ := ScaledVariation.uniform c q hgen sym hF (fun j => (hc j).1)
    (fun j => (hc j).2) ho
  refine ⟨C,hC,Eventually.of_forall fun ε => ?_⟩
  obtain ⟨V,hv,hk,he⟩ := h ε
  refine ⟨V,hv,hk,fun g hg => ?_⟩
  exact (VelocityNorm.error (state (H G)) ε (V g) _
    (VelocityEndpoint.endpoint c (fun j => (hc j).2) g L hL)).trans_le (he g hg)

theorem lower [DecidableEq G] [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hne : Admissible q) :
    1 + Betti.betaOne G ≤ value q hne :=
  NoiseFlow.lower q hq rels pres F hF sym hne (flow q hq F hF sym)

theorem sofic_vanishing [DecidableEq G] [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hs : Sofic.IsSofic G)
    (hi : value q (GroupDimension.of_sofic q hs) ≤ 1) : Betti.betaOne G = 0 :=
  CanonicalLower.vanishing q hq _ (lower q hq rels pres F hF sym (GroupDimension.of_sofic q hs)) hi

end
end Microstates.FlowLower
