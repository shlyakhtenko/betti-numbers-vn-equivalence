import Microstates.StripLaw
import Microstates.StripDistance
import Microstates.FibreNormal

namespace Microstates.GaussianCorner
open MeasureTheory CutAction StripRegular StripAlgebra StripCrossed StripMirror
  StripOverlap StripDistance Complementation FibreSpatial
open scoped InnerProductSpace ENNReal
noncomputable section
universe u v
variable {G : Type u} [Group G] {Ω : Type u} [MeasurableSpace Ω]
  (a : Data G Ω) (b : Exhaustion a)
local notation "B" => (GroupHilbert G →L[ℂ] GroupHilbert G)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
set_option maxHeartbeats 900000

def p := diag a (a.meas 1)

def translated (g : G) := left a g * p a * star (left a g)

/-- The copy of the group algebra is the restriction of a spatial amplification
of all bounded operators. The projection lives in the regular crossed product. -/
structure Model (ψ : G → ℝ) (ι : B →⋆ₐ[ℂ] Op) : Prop where
  inclusion : Function.Injective ι
  normal : ∀ {D : Type v} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    (T : D → B) (S : B), (∀ i, 0 ≤ T i) → Monotone T → IsLUB (Set.range T) S →
    IsLUB (Set.range fun i => ι (T i)) (ι S)
  belongs : ∀ {T : B}, T ∈ groupVonNeumannAlgebra G → ι T ∈ algebra a
  shift : ∀ g, ι (leftRegularOperator g) = left a g
  law : StripLaw.Law.{u,v} (algebra a) (StripWeight.trace a b) (integrate a b)
  proj : IsStarProjection (p a)
  mem : p a ∈ algebra a
  unit : StripWeight.trace a b (p a) = 1
  cycle : ∀ {x y : Op}, x ∈ algebra a → y ∈ algebra a →
    integrate a b (x*p a*y) = ⟪vac a (StripVector.vec (a.meas 1) (a.finite 1)),
      (y*x) (vac a (StripVector.vec (a.meas 1) (a.finite 1)))⟫_ℂ
  commute : ∀ g h, Commute (translated a g) (translated a h)
  mass : ∀ g, StripWeight.trace a b (p a * translated a g) = ENNReal.ofReal (a.q g)
  overlap : ∀ {T : B}, T ∈ groupVonNeumannAlgebra G → ∀ g,
    integrate a b (ι T * p a * translated a g) = (a.q g : ℂ) * groupVectorFunctional T
  finite : ∀ g, StripWeight.trace a b (star (delta a g)*delta a g) ≠ ⊤
  bounds : ∀ g, 1 - Real.exp (-ψ g) ≤
    (StripWeight.trace a b (star (delta a g)*delta a g)).toReal / 2 ∧
    (StripWeight.trace a b (star (delta a g)*delta a g)).toReal / 2 ≤ Real.sqrt (2 * ψ g)

theorem exists_model {ψ : G → ℝ} (hψ : Displacement.IsTest ψ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (a : Data G Ω) (b : Exhaustion a)
      (ι : B →⋆ₐ[ℂ] (Hilb a →L[ℂ] Hilb a)), Model.{u,v} a b ψ ι := by
  obtain ⟨Ω,m,A,_,⟨E⟩,h⟩ := exists_exhaustion hψ
  obtain ⟨I,Bs,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 A.μ)
  haveI : Nonempty I := by
    by_contra! hi
    let x := StripVector.vec (A.meas 1) (A.finite 1)
    have hx : x = 0 := by
      apply Bs.repr.injective
      apply lp.ext
      funext i
      exact isEmptyElim i
    have hz : ⟪x,x⟫_ℂ = 1 := by
      rw [StripVector.pair,Set.inter_self,Measure.real,A.mass,ENNReal.toReal_one,Complex.ofReal_one]
    rw [hx,inner_zero_left] at hz
    exact zero_ne_one hz
  refine ⟨Ω,m,A,E,amplify G Bs.repr,StripInclusion.injective A Bs.repr,
    FibreNormal.normal Bs.repr,StripInclusion.belongs A Bs.repr,StripInclusion.shift A Bs.repr,
    StripLaw.law A E,projection A _,event A _,StripSemifinite.unit A E,
    compressed A E (A.meas 1) (A.finite 1),?_,StripSemifinite.overlap A E,?_,
    StripDistance.finite A E,?_⟩
  · intro g k
    unfold translated p
    rw [subgraph,subgraph]
    exact commute_diag A _ _
  · intro T ht g
    unfold translated p
    rw [← mul_assoc,← mul_assoc]
    exact StripOverlap.overlap A E Bs.repr ht g
  · intro g
    rw [displacement]
    exact ⟨sub_le_sub_left (h g).1 1,(h g).2⟩

end
end Microstates.GaussianCorner
