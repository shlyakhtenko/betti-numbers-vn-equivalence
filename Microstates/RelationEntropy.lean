import Microstates.ScoreRegularity
import Microstates.EntropyFromFisher

namespace Microstates.RelationEntropy
open JacobianScore JacobianSecant JacobianTuple EntropyFromFisher
open FisherCut LogTail MeasureTheory MicrostateProfile Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (P : Fin m → Expr n) (X S : Fin n → A)

def Spectral (μ : Measure ℝ) (r : ℝ) : Prop :=
  ∀ u > 0, ∃ Q : Vec φ n →L[ℂ] Vec φ n, (∀ v, ‖Q v‖ ≤ ‖v‖) ∧
    (∀ v, level u * ‖Q v‖ ≤ ‖matrix φ ht P X X v‖) ∧
    r ≤ ‖Q (lift φ S)‖^2 + mass μ u

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {r C : ℝ}
    (hp : ∀ i, eval X (P i) = 0) (hs : Spectral φ ht P X S μ r)
    (hc : Comparison φ.toLinearMap X (score φ X S) C)
include hp hs hc

theorem dimension (hne : Approximable φ.toLinearMap X (Jung.cutoff X)) :
    Jung.deltaZero φ.toLinearMap X hne ≤ n - r := by
  obtain ⟨K,hK,h⟩ := JacobianScore.estimate φ ht P X S hp hs
  exact EntropyFromFisher.dimension _ _ hK (ScoreRegularity.integrable φ X S) h hc hne

theorem bounded (hlog : Integrable (fun t : ℝ => Real.log (max t 0)) μ) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Jung.packing φ.toLinearMap X a ≤ (n-r) * |Real.log a| + B := by
  obtain ⟨K,hK,h⟩ := JacobianScore.estimate φ ht P X S hp hs
  exact EntropyFromFisher.bounded _ _ hK (ScoreRegularity.integrable φ X S) h hc hlog

end
end Microstates.RelationEntropy
