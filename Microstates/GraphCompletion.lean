import Microstates.GraphClosure
import Microstates.AttachmentGraph

namespace Microstates.GraphCompletion
open CStarAbsorption GraphClosure MatrixFrame DensePair PairedLaw BoundedClosure
open scoped ComplexOrder
noncomputable section
variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : FaithfulTracialState A) (σ : FaithfulTracialState B) (E : StarSubalgebra ℂ (A × B))
local notation "S" => StarAlgHom.range (PairedLaw.right E)
local notation "N" => BoundedClosure.algebra σ S
local notation "μ" => closedStageState σ N

def into := (PairedLaw.right E).codRestrict N (fun x => inc σ S ⟨x,rfl⟩)

omit [PartialOrder A] [StarOrderedRing A] in
theorem dense : DenseImage μ (into σ E) := by
  intro a ε he
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (show a.val ∈ MomentClosure.close σ S from a.property) ε he
  refine ⟨x,?_⟩
  have eq := traceHilbertInclusion_norm_of_traceHom μ σ (BoundedClosure.algebra σ S).subtype
    (fun _ => rfl) (into σ E x-a)
  exact lt_of_eq_of_lt eq.symm hx

set_option maxHeartbeats 1600000 in
theorem extend (ha : Function.Surjective (traceGNSInclusion τ)) (hb : WickLimit.Complete σ)
    (ok : Matches τ σ E) (hd : DenseImage τ (PairedLaw.left E)) (fr : Frame σ S) :
    ∃ l : A →⋆ₐ[ℂ] B, (∀ x, σ.positiveMap (l x) = τ.positiveMap x) ∧
      (∀ x : E, l (PairedLaw.left E x) = PairedLaw.right E x) ∧ Frame σ l.range := by
  have onto := traceGNSInclusion_surjective_of_closed_balls μ (balls σ S hb)
  obtain ⟨e,tr,agree⟩ := DenseExtension.extend τ μ (PairedLaw.left E) (into σ E)
    ha onto hd (dense σ E) (fun x => ok x.val x.property)
  let l := (BoundedClosure.algebra σ S).subtype.comp (e : A →⋆ₐ[ℂ] N)
  have left : l.range ≤ N := by
    rintro _ ⟨x,rfl⟩
    exact (e x).property
  have right : S ≤ l.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨PairedLaw.left E x,congrArg Subtype.val (agree x)⟩
  exact ⟨l,tr,fun x => congrArg Subtype.val (agree x),
    FrameTransfer.transfer σ S l.range fr left (fun _ h => inc σ _ (right h))⟩

end
end Microstates.GraphCompletion
