import Microstates.BettiTrace
import Microstates.TraceGenerators
import Microstates.StableFinite

namespace Microstates.BettiIso
open OrbitInvariant CStarAbsorption CanonicalTrace Complementation
  DimensionLower GroupDimension MinimalTrace MicrostateProfile
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance (D : Type) [Group D] :
    IsClosed ((groupVonNeumannAlgebra D).toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (M D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {G H : Type} [Group G] [Group H] [Group.FG G] [Group.FG H]
    [Infinite G] [Infinite H] [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H]

theorem forward (hs : Sofic.IsSofic G) (ht : Sofic.IsSofic H)
    (e : M G ≃⋆ₐ[ℂ] M H) (h : Betti.betaOne G = 0) : Betti.betaOne H = 0 := by
  by_contra hn
  have fd := FCCenter.reduction hn
  let ψ := TraceGenerators.pull (state G) e.symm
  have hf : FiniteOrbit ψ.positiveMap :=
    OrbitInvariant.forward e (φ := (state G).positiveMap) (fun a => by
      change (state G).positiveMap (e.symm (e a)) = _
      rw [e.symm_apply_apply]) ((BettiOrbit.criterion hs).mp h)
  obtain ⟨C,hc,hd⟩ := TraceDomination.compare (groupVonNeumannAlgebra H) fd
    (TraceBlend.law (state H)) (TraceBlend.law ψ)
  obtain ⟨m,q,hq,_⟩ := SymmetricGenerators.exists_tuple H
  have hg := OrbitGroup.generates q hq
  have hg' := TraceGenerators.changeTrace (state H) ψ hc hd hg
  exact hn ((BettiTrace.criterion ht (CartesianTuple.symmetric _) fd hg ψ).mpr
    ((OrbitInvariant.criterion ψ.normalized ψ.tracial (CartesianTuple.symmetric _) hg').mp hf))

theorem infinite (hs : Sofic.IsSofic G) (ht : Sofic.IsSofic H)
    (e : M G ≃⋆ₐ[ℂ] M H) : Betti.betaOne G = 0 ↔ Betti.betaOne H = 0 :=
  ⟨forward hs ht e,forward ht hs e.symm⟩

omit [Group.FG G] [Group.FG H] [Infinite G] [Infinite H] [Group.IsFinitelyPresented G]
  [Group.IsFinitelyPresented H] in
theorem finite (e : M G ≃⋆ₐ[ℂ] M H) (h : Finite G) : Finite H := by
  letI := Fintype.ofFinite G
  obtain ⟨a,sa,ne,ha⟩ := FiniteCorner.exists_scalar G
  refine MinimalOrbit.finite (a := e a) (by rw [← map_star,sa])
    (fun z => ne (e.injective (z.trans (map_zero e).symm))) ?_
  intro b
  obtain ⟨x,rfl⟩ := e.surjective b
  obtain ⟨c,hc⟩ := ha x
  have he := congrArg e hc
  rw [map_mul,map_mul,show e (c • a) = c • e a from e.toAlgEquiv.toLinearEquiv.map_smul c a] at he
  exact ⟨c,he⟩

omit [Infinite G] [Infinite H] in
theorem invariant (hs : Sofic.IsSofic G) (ht : Sofic.IsSofic H)
    (e : M G ≃⋆ₐ[ℂ] M H) : Betti.betaOne G = 0 ↔ Betti.betaOne H = 0 := by
  cases finite_or_infinite G with
  | inl hf =>
    haveI := finite e hf
    exact iff_of_true Betti.betaOne_finite Betti.betaOne_finite
  | inr hi =>
    haveI : Infinite H := ⟨fun hf => hi.not_finite (finite e.symm hf)⟩
    exact infinite hs ht e

end
end Microstates.BettiIso
