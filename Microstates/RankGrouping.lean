import Microstates.CountableWick
import CStarAbsorption.FreeFactorNormClosure

namespace Microstates.RankGrouping
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  CountableWick FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1600000

theorem convert {A : Type} [CStarAlgebra A] (t : A →ₗ[ℂ] ℂ)
    (P : Option ℕ → StarSubalgebra ℂ A) (hf : Free t P) :
    FreeFactorFamily (fun i => (P i).toSubalgebra) t := by
  have aux {i x} (h : CenteredReducedWord (fun j => (P j).toSubalgebra) t i x) :
      match i with
      | none => x = 1
      | some j => Reduced t P j x := by
    induction h with
    | nil => rfl
    | @cons i a ha hc j x _ hj ih =>
      cases j with
      | none =>
        change x = 1 at ih
        change Reduced t P i (a*x)
        rw [ih,mul_one]
        exact .single ha hc
      | some k => exact Reduced.cons ha hc (fun e => hj (congrArg some e.symm)) ih
  intro i x hx
  exact hf (i := i) (x := x) (aux hx)

def row : Option ℕ → Set (Option ℕ)
  | none => {j | ∃ n : ℕ, j = some (2*n)}
  | some n => {some (2*n+1)}

theorem separate : Pairwise (fun i j => Disjoint (row i) (row j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  intro a hi hj
  cases i <;> cases j
  · exact ne rfl
  · obtain ⟨n,rfl⟩ := hi
    simp [row] at hj
    omega
  · obtain ⟨n,rfl⟩ := hj
    simp [row] at hi
    omega
  · simp [row] at hi hj
    subst a
    have eq := Option.some.inj hj
    exact ne (congrArg some (by omega))

def pieces (i : Option ℕ) :=
  (StarAlgebra.adjoin ℂ {a | ∃ j : row i, a ∈ BoundedClosure.algebra (state F) (D j.val)}).topologicalClosure

theorem grouped : FreeFactorFamily (fun i => (pieces i).toSubalgebra)
    (state F).positiveMap.toLinearMap := by
  let t := (groupVectorFunctionalCLM F).comp (Alg F).toSubalgebra.toSubmodule.subtypeL
  exact freeFactorFamily_grouped_star_normClosure
    (fun i => BoundedClosure.algebra (state F) (D i)) t (state F).normalized
    (convert _ _ CountableWick.independent) row separate

theorem inc {i j : Option ℕ} (hj : j ∈ row i) {a : Alg F}
    (ha : a ∈ BoundedClosure.algebra (state F) (D j)) : a ∈ pieces i :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨⟨j,hj⟩,ha⟩)

theorem closed (i : Option ℕ) : IsClosed (pieces i : Set (Alg F)) :=
  StarSubalgebra.isClosed_topologicalClosure _

end
end Microstates.RankGrouping
