import Microstates.StageDensity

/-! Tracial identifications and changing stages in the proof of Lemma 5.3. -/
namespace Microstates.StageIdentification
open CStarAbsorption Complementation CanonicalTrace StageDensity
open scoped ComplexOrder Classical
noncomputable section
abbrev Alg (G : Type*) [Group G] := (groupVonNeumannAlgebra G).toStarSubalgebra
structure Iso (G K : Type*) [Group G] [Group K] where
  e : Alg G ≃⋆ₐ[ℂ] Alg K
  trace : ∀ a, groupVectorFunctional (e a).val = groupVectorFunctional a.val

variable {G H K : Type*} [Group G] [Group H] [Group K]
local instance (D : Type*) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type*) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

def update (p : Iso G K) (q : Iso G H) : Iso H K where
  e := q.e.symm.trans p.e
  trace x := by
    change groupVectorFunctional (p.e (q.e.symm x)).val = _
    rw [p.trace,← q.trace (q.e.symm x),StarAlgEquiv.apply_symm_apply]

def rep (p : Iso G K) := transport p.e (regular G)

theorem character_rep (p : Iso G K) (g : G) :
    (state K).positiveMap (rep p g).val = if g = 1 then 1 else 0 :=
  (p.trace (regular G g).val).trans (character G g)

theorem total (p : Iso G K) :
    DenseRange (fun a => traceHilbertInclusion (faithfulTraceOfState (state K))
      (StageTests.eval (rep p) a)) :=
  transfer (state K) p.e p.trace

theorem separable_target (K : Type*) [Group K] [Countable K] :
    TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState (state K))) :=
  separable (state K) _ (total (G := K) (K := K) ⟨StarAlgEquiv.refl,fun _ => rfl⟩)

def test (G : Type*) [Group G] := StageTests.eval (regular G)

set_option maxHeartbeats 800000 in
theorem step (p : Iso G K) (q : Iso G H) (a : G →₀ ℂ) (b : H →₀ ℂ) :
    dist (traceHilbertInclusion (faithfulTraceOfState (state K)) (StageTests.eval (rep p) a))
      (traceHilbertInclusion (faithfulTraceOfState (state K)) (StageTests.eval (rep (update p q)) b)) =
    dist (column (q.e (test G a))) (column (test H b)) := by
  have he : p.e (test G a) = (update p q).e (q.e (test G a)) := by
    change _ = p.e (q.e.symm (q.e (test G a)))
    rw [StarAlgEquiv.symm_apply_apply]
  let J := traceHilbertInclusion (faithfulTraceOfState (state K))
  have h₁ : StageTests.eval (rep p) a = (update p q).e (q.e (test G a)) :=
    (evaluate p.e (regular G) a).trans he
  have h₂ : StageTests.eval (rep (update p q)) b = (update p q).e (test H b) :=
    evaluate (update p q).e (regular H) b
  exact (congrArg₂ dist (congrArg J h₁) (congrArg J h₂)).trans
    (distance (state K) (update p q).e (update p q).trace (q.e (test G a)) (test H b))

end
end Microstates.StageIdentification
