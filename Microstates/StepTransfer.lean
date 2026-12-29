import Microstates.StageIdentification
import Microstates.WordAAP

namespace Microstates.StepTransfer
open CStarAbsorption Complementation StageIdentification StageTests StageDensity
  CanonicalTrace ThreeSteps WordAAP
open scoped ComplexOrder
noncomputable section
variable {G H D : Type*} [Group G] [Group H] [Group D]
local instance (L : Type*) [Group L] :
    IsClosed (Alg L : Set (GroupHilbert L →L[ℂ] GroupHilbert L)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra L)
local instance (L : Type*) [Group L] : StarOrderedRing (Alg L) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra L)

def compare (ψ : Iso G D) (Φ : Iso H D) : Iso G H where
  e := ψ.e.trans Φ.e.symm
  trace a := (Φ.trace (Φ.e.symm (ψ.e a))).symm.trans
    ((congrArg (fun x : Alg D => groupVectorFunctional x.val) (Φ.e.apply_symm_apply (ψ.e a))).trans
      (ψ.trace a))

theorem mapped {A : Type*} [CStarAlgebra A] (v : H →* unitary A)
    (r : G →* H) (x : G →₀ ℂ) :
    eval (v.comp r) x = eval v (Finsupp.mapDomain r x) := by
  unfold eval
  rw [Finsupp.sum_mapDomain_index (h := fun g (z : ℂ) =>
    z • (v g).val) (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem push (r : G →* H) (Φ : Iso H D) (x : G →₀ ℂ) :
    eval ((rep Φ).comp r) x = Φ.e (test H (Finsupp.mapDomain r x)) := by
  exact (mapped _ _ _).trans (evaluate Φ.e (regular H) _)

theorem halves {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {a b c : A} {ε : ℝ}
    (h : gap τ a c < ε/2) (k : gap τ b c < ε/2) :
    dist (traceHilbertInclusion (faithfulTraceOfState τ) a)
      (traceHilbertInclusion (faithfulTraceOfState τ) b) < ε := by
  refine (dist_triangle _ (traceHilbertInclusion (faithfulTraceOfState τ) c) _).trans_lt ?_
  rw [dist_comm _ (traceHilbertInclusion (faithfulTraceOfState τ) b),
    dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact (add_lt_add h k).trans_eq (add_halves ε)

theorem estimate (r : G →* H) (ψ : Iso G D) (Φ : Iso H D) (j : G →* unitary (Alg D))
    (x : G →₀ ℂ) {ε : ℝ}
    (hp : gap (state D) (eval (rep ψ) x) (eval j x) < ε/2)
    (hq : gap (state D) (eval ((rep Φ).comp r) x) (eval j x) < ε/2) :
    dist (column ((compare ψ Φ).e (test G x)))
      (column (test H (Finsupp.mapDomain r x))) < ε := by
  have eq : Φ.e ((compare ψ Φ).e (test G x)) = eval (rep ψ) x :=
    (Φ.e.apply_symm_apply (ψ.e (test G x))).trans (evaluate ψ.e (regular G) x).symm
  let J := traceHilbertInclusion (faithfulTraceOfState (state D))
  exact ((distance (state D) Φ.e Φ.trace _ _).symm.trans
    (congrArg₂ dist (congrArg J eq) (congrArg J (push r Φ x).symm))).trans_lt
    (halves (state D) hp hq)

end
end Microstates.StepTransfer
