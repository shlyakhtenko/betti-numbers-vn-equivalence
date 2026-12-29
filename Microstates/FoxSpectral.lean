import Microstates.PositiveMatrix
import Microstates.ColumnCut

namespace Microstates.FoxSpectral
open JacobianSecant JacobianTuple Complementation PositiveRelators PositiveMatrix MeasureTheory
open scoped ComplexOrder
attribute [local instance] Microstates.Regular.regularAction
noncomputable section
variable {G : Type} [Group G] {m k n : ℕ}
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))

def basis (G : Type) [Group G] (n : ℕ) (i : Fin n) : W G n :=
  PiLp.single 2 i (groupDelta 1)

def law (D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)) :=
  ColumnCut.measure (op D) (basis G n)

instance finite (D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)) :
    IsFiniteMeasure (law D) := by unfold law; infer_instance

def LogIntegrable (G : Type) [Group G] : Prop :=
  ∀ (n k : ℕ) (D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)),
    Integrable (fun t => Real.log (max t 0)) (law D)

theorem spectral [Infinite G] [Group.FG G]
    (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q)
    (r : Fin k → List (Fin (m+m))) (hr : DoubledTest.Tests q r)
    (P : Fin k → Expr (m+m)) (X S : Fin (m+m) → A)
    (L : Fin (m+m) → Vec φ (m+m) →L[ℂ] W G (m+m))
    (R : Fin (m+m) → Vec φ k →L[ℂ] W G k)
    (hx : ∀ i, L i (lift φ S) = basis G (m+m) i)
    (hl : ∀ y, ∑ i, ‖L i y‖^2 ≤ ‖y‖^2)
    (hb : ∀ y, ∑ i, ‖R i y‖^2 ≤ ‖y‖^2)
    (he : ∀ v i j, R i (matrix φ ht P X X v) j =
      Cocycle.fox (doubled q) (L i v).ofLp (word (r j))) :
    ∃ D : Matrix (Fin k) (Fin (m+m)) (MonoidAlgebra ℤ G),
      RelationEntropy.Spectral φ ht P X S (law D) (((m+m : ℕ) : ℝ) - (1 + Betti.betaOne G)) := by
  obtain ⟨D,hd,hk⟩ := PositiveMatrix.realize q hr
  refine ⟨D,?_⟩
  rw [← PositiveMatrix.rank q hq hk]
  apply ColumnCut.transfer (matrix φ ht P X X) (lift φ S) (op D) L (basis G (m+m)) hx hl
  intro y
  apply le_trans _ (hb (matrix φ ht P X X y))
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : op D (L i y) = R i (matrix φ ht P X X y) :=
    PiLp.ext fun j => (hd _ j).trans (he y i j).symm
  rw [h]

end
end Microstates.FoxSpectral
