import Microstates.GraphIntertwine
import Microstates.GlobalAction

namespace Microstates.RotationPullback
open GlobalAction
open AllTimes
open FiltrationAction ActionLaw
open RotationChain
open PrefixPair PairTest
open ActionCandidate DyadicLimit
open FreeComplements CocycleWeights BrownianOrbit
open RotationRecovery TraceGraph
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)

variable (hc : ∀ j, IsRegularCocycle (c j)) {t : ℝ}

theorem equivariant (g : G) {x y z : Alg (H G)}
    (hx : Maps (RotationMap.rotate c t) x y) (hy : Maps (alpha c g t) y z)
    (hreg : ∀ j, IsRegularCocycle (c j)) :
    Maps (RotationMap.rotate c t) (BrownianOrbit.act G g x) z := by
  have hm (a : AdaptedLimit.past G m t) : RotationMap.rotate c t a ∈ AdaptedLimit.past G m t := by
    apply RotationRecovery.included c t
    rw [← RotationMap.range]
    exact ⟨a,rfl⟩
  have e : Maps ((RotationMap.rotate c t).comp (ShiftPast.move m g t)) x z := by
    refine GraphIntertwine.transport (state (H G)) (coord G (m := m)) t
      (RotationMap.rotate c t) (alpha c g t) (ShiftPast.move m g t)
      (RotationMap.trace c t) (ActionCandidate.trace c g t)
      (fun a => BrownianOrbit.trace G g a.val) hm ?_ hx hy
    intro s hs he i
    let a : AdaptedLimit.past G m t := ⟨coord G s i,TimePast.mem _ _ hs he i⟩
    have k : Maps (RotationMap.rotate c t) (coord G s (g*i.1,i.2))
        (RotationMap.rotate c t (ShiftPast.move m g t a)) :=
      ⟨_,ShiftPast.shift g s i,rfl⟩
    exact ⟨_,_,RotationMap.moves c hs he i,RotationAction.shifted c hreg g i hs he,
      ⟨a,rfl,k.unique (RotationMap.moves c hs he _)⟩⟩
  obtain ⟨a,rfl,he⟩ := e
  exact ⟨ShiftPast.move m g t a,rfl,he⟩

theorem inject {x y z : Alg (H G)} (hx : Maps (RotationMap.rotate c t) x z)
    (hy : Maps (RotationMap.rotate c t) y z) : x = y := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  exact congrArg (fun u : AdaptedLimit.past G m t => u.val)
    ((RotationMap.extend c t).choose.injective (Subtype.ext (ha.trans hb.symm)))

include hc in
theorem law (ht : 0 ≤ t) (P : G → Alg (H G))
    (hp : ∀ g, Maps (RotationMap.rotate c t) (P g) (U c t g)) :
    Twist.Law (image G) P := by
  constructor
  · intro g
    have hu := CocyclePath.unit c t g
    have a := (hp g).adj.mul (hp g)
    have b := (hp g).mul (hp g).adj
    rw [hu.1] at a
    rw [hu.2] at b
    exact ⟨inject c a (TraceGraph.one _),inject c b (TraceGraph.one _)⟩
  intro g h
  have e := equivariant c g (hp h) (ActionMultiplication.image c g h hc ht) hc
  have k := (hp g).mul e
  rw [← mul_assoc,(CocyclePath.unit c t g).2,one_mul] at k
  have he := inject c (hp (g*h)) k
  rw [he,BrownianOrbit.formula]
  simp only [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

end
end Microstates.RotationPullback
