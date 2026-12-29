import Microstates.GroupWords

namespace Microstates.FoxDerivative
open JacobianSecant JacobianTuple PositiveRelators GroupLetters GroupWords Complementation
open scoped ComplexOrder
attribute [local instance] Microstates.Regular.regularAction
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m k : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A) (hu : ∀ a, star (u a) = u a⁻¹)

include hu in
theorem pull (b : φ.GNS →L[ℂ] GroupHilbert G)
    (hb : ∀ a y, b (rotate φ ht u a y) = a • b y)
    (v : Vec φ (m+m)) (w : List (Fin (m+m))) :
    b (tangent φ ht q u v w) =
      Cocycle.fox (doubled q) (fun i => b (direction φ ht q u v i)) (word w) := by
  induction w with
  | nil => simp only [tangent,poly,JacobianSecant.diff,ContinuousLinearMap.zero_apply,
      map_zero,word,List.map_nil,List.prod_nil,Cocycle.fox_one]
  | cons i w ih =>
    rw [product φ ht q u hu,map_add,hb,ih,show word (i::w) = FreeGroup.of i * word w from rfl,
      Cocycle.fox_mul,Cocycle.fox_of]

include hu in
theorem row (b : φ.GNS →L[ℂ] GroupHilbert G)
    (hb : ∀ a y, b (rotate φ ht u a y) = a • b y)
    (r : Fin k → List (Fin (m+m))) (hr : DoubledTest.Tests q r)
    (v : Vec φ (m+m)) (j : Fin k) :
    b (matrix φ ht (fun i => relation (r i)) (cart q u) (cart q u) v j) =
      Cocycle.fox (doubled q) (fun i => b (direction φ ht q u v i)) (word (r j)) := by
  rw [JacobianTuple.apply,at_relation φ ht q u v _ (hr.1 j),pull φ ht q u hu b hb]

end
end Microstates.FoxDerivative
