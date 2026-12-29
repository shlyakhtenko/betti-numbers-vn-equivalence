import Microstates.RelativeApproximation
import Microstates.WeightedBlocks
import Microstates.BlockMap

namespace Microstates.FiniteApproximation
open CStarAbsorption Complementation CanonicalTrace StageIdentification Filter
  ThreeSteps BasisTransport ImageBasis AmalgamShuffle
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {P Q A C : Type}
    [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]
    [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [FiniteDimensional ℂ C]
    (γ : FaithfulTracialState C) (τ : FaithfulTracialState Q)
    (μ : FaithfulTracialState P) (σ : FaithfulTracialState A)
    (l : C →⋆ₐ[ℂ] Q) (m : C →⋆ₐ[ℂ] P) (J : Q →⋆ₐ[ℂ] A) (K : P →⋆ₐ[ℂ] A)

theorem frame : ∃ j : C →⋆ₐ[ℂ] Alg F, (∀ c, (state F).positiveMap (j c) = γ.positiveMap c) ∧
    MatrixFrame.Frame (state F) j.range := by
  obtain ⟨I,inst,o,p,v,w,s,root,hw,total,eq,pt,mini,sep⟩ := MatrixData.extract γ
  obtain ⟨q,u,D,h,one,qt,fr,_,link,anchor,gen⟩ := WeightedBlocks.build o w hw total root eq
  have ne (i : I) : q i ≠ 0 := by
    intro e
    have a := qt i
    rw [e,map_zero] at a
    exact (Complex.ofReal_ne_zero.mpr (hw i).ne') a.symm
  have t : MatrixData.System o q u := ⟨h,one,ne,fun i => (link i).1,anchor⟩
  obtain ⟨j,r,tr⟩ := BlockMap.identify γ (state F) s t root mini sep
    (fun i => (qt i).trans (pt i).symm) D (fun i => (link i).2) gen
  have fr' : MatrixFrame.Frame (state F) j.range :=
    (congrArg (MatrixFrame.Frame (state F)) r).mpr fr
  exact ⟨j,tr,fr'⟩

theorem model : Model γ := by
  obtain ⟨j,tr,fr'⟩ := frame γ
  obtain ⟨g,hg⟩ := FirstCoordinate.presents j fr'
  exact ⟨j,g,tr,hg⟩

set_option maxHeartbeats 1800000 in
theorem pointwise
    (e : Alg F ≃⋆ₐ[ℂ] Q) (te : ∀ x, τ.positiveMap (e x) = (state F).positiveMap x)
    (f : Alg F ≃⋆ₐ[ℂ] P) (tf : ∀ x, μ.positiveMap (f x) = (state F).positiveMap x)
    (hl : ∀ c, τ.positiveMap (l c) = γ.positiveMap c)
    (hm : ∀ c, μ.positiveMap (m c) = γ.positiveMap c)
    (hJ : ∀ x, σ.positiveMap (J x) = τ.positiveMap x)
    (hK : ∀ x, σ.positiveMap (K x) = μ.positiveMap x)
    (agree : K.comp m = J.comp l)
    (ha : Function.Surjective (traceGNSInclusion σ))
    (free : CornerWord.Free σ (centered σ l J K.range))
    (gen : ∀ S : StarSubalgebra ℂ A, J.range ≤ S → K.range ≤ S →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap σ y a < ε) :
    ∃ θ : ℕ → Q ≃⋆ₐ[ℂ] A, (∀ n x, σ.positiveMap (θ n x) = τ.positiveMap x) ∧
      (∀ n c, θ n (l c) = J (l c)) ∧
      ∀ x ε, 0 < ε → ∀ᶠ n in atTop, gap σ (θ n x) (J x) < ε := by
  exact RelativeApproximation.pointwise γ τ μ σ l m J K (model γ)
    e te f tf hl hm hJ hK agree ha free gen

end
end Microstates.FiniteApproximation
