import Microstates.CutoffMass
import Microstates.RelationEntropy

namespace Microstates.JacobianRank
open JacobianScore JacobianSecant JacobianTuple EntropyFromFisher
open FisherCut LogTail MeasureTheory MicrostateProfile Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (P : Fin m → Expr n) (X S : Fin n → A)

def measure := VectorMeasure.law (matrix φ ht P X X) (lift φ S)

instance finite : IsFiniteMeasure (measure φ ht P X S) := by unfold measure; infer_instance

def rank := ‖(matrix φ ht P X X).kerᗮ.starProjection (lift φ S)‖^2

theorem spectral :
    RelationEntropy.Spectral φ ht P X S (measure φ ht P X S) (rank φ ht P X S) := by
  intro u hu
  let T := matrix φ ht P X X
  refine ⟨FunctionalCutoff.cut T (level u),FunctionalCutoff.contraction T _,
    FunctionalCutoff.bound T (pos u),?_⟩
  unfold rank
  rw [← CutoffMass.identity]
  exact VectorTail.lower T _ (pos u) (Real.exp_le_one_iff.mpr (by linarith))

variable {C : ℝ} (hp : ∀ i, eval X (P i) = 0)
    (hc : Comparison φ.toLinearMap X (score φ X S) C)
include hp hc

include ht in
theorem dimension (hne : Approximable φ.toLinearMap X (Jung.cutoff X)) :
    Jung.deltaZero φ.toLinearMap X hne ≤ n - rank φ ht P X S :=
  RelationEntropy.dimension φ ht P X S hp (spectral φ ht P X S) hc hne

theorem bounded (hlog : Integrable (fun t : ℝ => Real.log (max t 0)) (measure φ ht P X S)) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Jung.packing φ.toLinearMap X a ≤ (n-rank φ ht P X S) * |Real.log a| + B :=
  RelationEntropy.bounded φ ht P X S hp (spectral φ ht P X S) hc hlog

end
end Microstates.JacobianRank
