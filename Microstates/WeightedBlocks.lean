import Microstates.MatrixAssembly
import Microstates.AbelianModel

namespace Microstates.WeightedBlocks
open CountableWick SplitWick Repack WeightedArcs ArcProjection ArcSample CircleModel
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  MomentClosure FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1800000
local notation "τ" => (state F)

open MatrixAssembly MatrixFrame MatrixRow

theorem build {I : Type} [Fintype I] (o : I → I) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (total : ∑ i, w i = 1)
    (root : ∀ i, o (o i) = o i) (eq : ∀ i, w (o i) = w i) :
    ∃ (p v : I → Alg F) (B : StarSubalgebra ℂ (Alg F)),
      Blocks p ∧ (∑ i, p i = 1) ∧ (∀ i, (state F).positiveMap (p i) = (w i : ℂ)) ∧
      Frame τ B ∧ (∀ i, p i ∈ B) ∧ (∀ i, Link p o i (v i) ∧ v i ∈ B) ∧
      (∀ i, o i = i → v i = p i) ∧
      ∀ M : StarSubalgebra ℂ (Alg F), (∀ i, p i ∈ M) → (∀ i, v i ∈ M) → B ≤ M := by
  letI : Nontrivial (Alg F) := ⟨⟨1,0,fun e => by
    have a := congrArg (state F).positiveMap e
    rw [(state F).normalized,map_zero] at a
    exact one_ne_zero a⟩⟩
  obtain ⟨p,h,one,pt,fr⟩ := AbelianModel.weighted w hw total
  let D := (DiagonalMap.embed p h one).range
  have mem (i : I) : p i ∈ D := ⟨DiagonalMap.atom i,DiagonalMap.hits p h one i⟩
  have iso (i : I) : Isolated D (p i) := by
    rintro _ ⟨y,rfl⟩
    exact ⟨y i,DiagonalMap.cut p h y i⟩
  have ne (i : I) : p i ≠ 0 := by
    intro e
    have a := pt i
    rw [e,map_zero] at a
    exact (Complex.ofReal_ne_zero.mpr (hw i).ne') a.symm
  have c := WickLimit.complete τ (traceGNSInclusion_surjective_of_normal
    (groupVonNeumannAlgebra F) τ (CanonicalTrace.normal F))
  obtain ⟨B,v,f,inc,hv,hroot,gen⟩ := assemble τ D p o c fr h mem iso ne root
    (fun i => by rw [pt,pt,eq])
  refine ⟨p,v,B,h,one,pt,f,fun i => inc (mem i),hv,hroot,?_⟩
  intro M hm
  apply gen M
  rintro _ ⟨y,rfl⟩
  change ∑ i, y i • p i ∈ M
  exact M.sum_mem fun i _ => M.smul_mem (hm i) _

end
end Microstates.WeightedBlocks
