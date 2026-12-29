import Microstates.FirstCoordinate
import Microstates.BasisTransport
import Microstates.ArcWick
import Microstates.ArcRecovery
import Microstates.DiagonalMap

namespace Microstates.AbelianModel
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

variable {C I : Type} [CStarAlgebra C] [Fintype I] [PartialOrder C] [StarOrderedRing C]

theorem weighted (w : I → ℝ) (hw : ∀ i, 0 < w i) (total : ∑ i, w i = 1) :
    ∃ (p : I → Alg F) (blocks : Blocks p) (one : ∑ i, p i = 1),
      (∀ i, (state F).positiveMap (p i) = (w i : ℂ)) ∧
      MatrixFrame.Frame τ (DiagonalMap.embed p blocks one).range := by
  obtain ⟨a,b,part⟩ := partition w hw total
  have c := WickLimit.complete τ (traceGNSInclusion_surjective_of_normal
    (groupVonNeumannAlgebra F) τ (CanonicalTrace.normal F))
  have h := UniformCircle.calculus τ (u 0) (haar 0)
  choose p hp using exists_flag h c w a
  obtain ⟨blocks,one⟩ := ArcProjection.blocks h hp part
  obtain ⟨x,hx⟩ := exists_signal h c part b
  let l := DiagonalMap.embed p blocks one
  have inc (i : I) : p i ∈ l.range := ⟨DiagonalMap.atom i,DiagonalMap.hits p blocks one i⟩
  have inside := UniformCircle.inside τ (u 0) (SplitWick.block none)
    (show (u 0).val ∈ SplitWick.block none from generator none)
  have sub : l.range ≤ P none := by
    rintro _ ⟨y,rfl⟩
    change ∑ i, y i • p i ∈ P none
    exact (P none).sum_mem fun i _ => (P none).smul_mem
      ((hp i).belongs _ inside) _
  have cut : ∀ y ∈ l.range, ∀ i, ∃ d : ℂ, p i*y = d • p i := by
    rintro _ ⟨y,rfl⟩ i
    exact ⟨y i, DiagonalMap.cut p blocks y i⟩
  have comm (i : I) : p i*x = x*p i :=
    ((hp i).mul hx).unique (hx.mul (hp i)) h (.of_forall fun z => mul_comm _ _)
  have recov : ∀ M : StarSubalgebra ℂ (Alg F), l.range ≤ M → x ∈ M →
      (u 0).val ∈ close τ M := by
    intro M m mx
    simpa only [unitaryCircleCalculus_coordinate] using
      ArcRecovery.generates h hp hx hw part M (fun i => m (inc i)) mx (fourier 1)
  refine ⟨p,blocks,one,ArcProjection.trace h hp hw b,?_⟩
  exact FirstCoordinate.frame p x l.range sub inc blocks one cut comm
    (hx.belongs _ inside) (ArcWick.centered h hp hx hw b part)
    (CirclePolynomial.real hx h) recov

theorem model (γ : FaithfulTracialState C) (e : C ≃⋆ₐ[ℂ] (I → ℂ)) :
    BasisTransport.Model γ := by
  obtain ⟨w,hw,total,formula⟩ := DiagonalMap.weights e γ
  obtain ⟨p,blocks,one,pt,fr⟩ := weighted w hw total
  let l := (DiagonalMap.embed p blocks one).comp (e : C →⋆ₐ[ℂ] (I → ℂ))
  have tr (y : C) : (state F).positiveMap (l y) = γ.positiveMap y := by
    change (state F).positiveMap (∑ i, e y i • p i) = _
    rw [formula y]
    simp only [map_sum,map_smul,smul_eq_mul,pt]
  have eq : l.range = (DiagonalMap.embed p blocks one).range := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨e y,rfl⟩
    · rintro _ ⟨y,rfl⟩
      refine ⟨e.symm y,?_⟩
      change DiagonalMap.embed p blocks one (e (e.symm y)) = _
      rw [e.apply_symm_apply]; rfl
  have fr' : MatrixFrame.Frame τ l.range := congrArg (MatrixFrame.Frame τ) eq |>.mpr fr
  obtain ⟨r,hr⟩ := FirstCoordinate.presents l fr'
  exact ⟨l,r,tr,hr⟩

end
end Microstates.AbelianModel
