import Microstates.AttachmentGraph
import Microstates.ScalarReference

namespace Microstates.StageGraph
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  GroupAttachments PairedLaw MatrixFrame CornerRepresentation DensePair BasisTransport
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 2200000
variable {D P G J : Type} [CommGroup D] [Fintype D] [Group P] [Group G]
  [Fintype J] [Nonempty J]

def HasGraph (G : Type) [Group G] : Prop :=
  ∃ E : StarSubalgebra ℂ (Alg G × Alg F), Matches (state G) (state F) E ∧
    DenseImage (state G) (PairedLaw.left E) ∧ Frame (state F) (PairedLaw.right E).range

theorem attach (m : Diagram D P (D × FreeGroup J) G)
    (stage : Stage m) (j : Alg P →⋆ₐ[ℂ] Alg F)
    (tj : ∀ c, (state F).positiveMap (j c) = (state P).positiveMap c)
    (fr : Frame (state F) j.range) : HasGraph G := by
  obtain ⟨l,f,h,tl,hp,ht⟩ := stage
  let r : ∀ i, Rep (G := FreeGroup J) (f i 1) := fun i => {
    val g := f i (regular (FreeGroup J) g).val
    one := by rw [map_one,Submonoid.coe_one]
    mul g k := by rw [map_mul,Submonoid.coe_mul,h.mult]
    adj g := by rw [← h.adj,map_inv]; rfl }
  have hz (i g) (ne : g ≠ 1) : (state G).positiveMap ((r i).val g) = 0 := by
    change (state G).positiveMap (f i (regular (FreeGroup J) g).val) = 0
    rw [ht,character,if_neg ne,mul_zero]
  have dense (i) : Set.range (f i) ⊆ CornerGroupClosure.space (state G) (r i) :=
    RowClosure.contains (state G) (r i) (f i) _ (h.mult i) (h.adj i) (ht i) id (fun _ => rfl)
  let e := FreeGroup.freeGroupCongr (Equiv.prodPUnit J : J × Unit ≃ J).symm
  obtain ⟨E,_,ok,d,mf⟩ := AttachmentGraph.realize (state G) (state F) l j f e h
    (fun i => ⟨_,hp i⟩) fr (fun c => (tl c).trans (tj c).symm) r hz
    (fun i g => ⟨_,rfl⟩) dense
  exact ⟨E,ok,d,mf⟩

theorem finite [Finite P] (m : Diagram D P (D × FreeGroup J) G)
    (stage : Stage m) : HasGraph G := by
  letI := ScalarReference.finite P
  obtain ⟨j,tj,fr⟩ := FiniteApproximation.frame (state P)
  exact attach m stage j tj fr

open StageSplit StageAttachment StagePairs
attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem fresh (n : ℕ) : HasGraph (CommonStage.P n) :=
  finite (freshDiagram n) (GroupAttachments.fresh n)

theorem initial (n : ℕ) : HasGraph (Mid n) :=
  finite (firstDiagram n) (GroupAttachments.initial n)

end
end Microstates.StageGraph
