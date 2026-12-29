import Microstates.FrameOrbit
import Microstates.StablePair
import Microstates.BettiTrace
import Microstates.TraceGenerators
import Microstates.StableFinite

namespace Microstates.TheoremA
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
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H]

open StableAlgebra Stabilization StableCoding CornerChart

theorem forward [Infinite G] [Infinite H] (hs : Sofic.IsSofic G) (ht : Sofic.IsSofic H)
    (f : Equivalent G H) (h : Betti.betaOne G = 0) : Betti.betaOne H = 0 := by
  by_contra hn
  obtain ⟨fg,fh⟩ := StableCenter.reduction f hn
  obtain ⟨e⟩ := f
  obtain ⟨n,v,vp,vq,vs⟩ := StablePair.opposite e fg
  obtain ⟨r,u,hu,us⟩ := StableFrame.frame e fh
  let D := coordinate H
  let E := CornerChart.transport (coordinate G) e
  let T := FrameRange.chart D E v vp vq vs
  obtain ⟨m,q,hq,_⟩ := SymmetricGenerators.exists_tuple H
  obtain ⟨l,z,hz,_⟩ := SymmetricGenerators.exists_tuple G
  have hg := OrbitGroup.generates q hq
  apply hn
  apply (BettiTrace.criterion ht (CartesianTuple.symmetric _) fh hg (state H)).mpr
  refine FrameOrbit.transfer D E v u vp vq vs (fun i => (hu i).2) (fun i => (hu i).1)
    us (state H).normalized (state H).tracial (CartesianTuple.symmetric _) hg
    (CartesianTuple.symmetric _) (OrbitGroup.generates z hz)
    (σ := (CornerState.state T).positiveMap.toLinearMap) ?_ (CornerState.formula T) ?_
  · change 0 < ‖StableWeights.weight T 1‖
    exact (CornerState.pos T).trans_le (Complex.re_le_norm _)
  · intro d Y hy gy
    exact (BettiTrace.corner hs hy fg gy T).mp h

theorem invariant (hs : Sofic.IsSofic G) (ht : Sofic.IsSofic H)
    (f : Equivalent G H) : Betti.betaOne G = 0 ↔ Betti.betaOne H = 0 := by
  rcases finite_or_infinite G with hf | hi
  · obtain ⟨a,b⟩ := StableFinite.betti f (Or.inl hf)
    exact iff_of_true a b
  rcases finite_or_infinite H with hf | hj
  · obtain ⟨a,b⟩ := StableFinite.betti f (Or.inr hf)
    exact iff_of_true a b
  exact ⟨forward hs ht f,forward ht hs (by obtain ⟨e⟩ := f; exact ⟨e.symm⟩)⟩

theorem criterion [Infinite G] (hs : Sofic.IsSofic G) :
    Betti.betaOne G = 0 ↔ FiniteOrbit (state G).positiveMap :=
  BettiOrbit.criterion hs

theorem generators [Infinite G] (hs : Sofic.IsSofic G) :
    Betti.betaOne G = 0 ↔ ∀ {d : ℕ} (Y : Fin d → M G), (∀ i, IsSelfAdjoint (Y i)) →
      Generates (state G).positiveMap Y → OneBounded.Tuple (state G).positiveMap.toLinearMap Y := by
  classical
  constructor
  · intro h d Y hy gy
    exact OrbitReturn.one _ _ (BettiTrace.models hs hy)
      ((OrbitInvariant.criterion (state G).normalized (state G).tracial hy gy).mp
        ((criterion hs).mp h))
  · intro h
    obtain ⟨m,q,hq,sym⟩ := SymmetricGenerators.exists_tuple G
    exact (SoficUniform.criterion q hq sym hs).mpr
      (h _ (CartesianTuple.symmetric _) (OrbitGroup.generates q hq))

end
end Microstates.TheoremA
