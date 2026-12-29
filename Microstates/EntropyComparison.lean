import Microstates.PredictorProbability
import Microstates.IntegratedRisk
import Microstates.WickPacking

namespace Microstates.EntropyComparison
open JacobianScore EntropyFromFisher MicrostateProfile FreeConjugation
open scoped ComplexOrder GaussianPacking
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n : ℕ} (X : Fin n → A) (S : ℕ → A)

theorem comparison (hτ : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, IsSelfAdjoint (S i))
    (hw : ∀ i, WickChain.Standard φ.toLinearMap (S i))
    (B : Option ℕ → StarSubalgebra ℂ A) (hf : Free φ.toLinearMap B)
    (hX : ∀ i, X i ∈ B none) (hS : ∀ i, S i ∈ B (some i))
    (hne : Approximable φ.toLinearMap X (Jung.cutoff X)) :
    ∃ C, Comparison φ.toLinearMap X (score φ X (fun j => S j)) C := by
  have hm : JointProbability.mixed φ.toLinearMap X S (Jung.cutoff X) :=
    TraceProducts.mixed_of_products hx hs
      (RecursiveProducts.factorization hτ (CyclicRecursion.gaussian (GaussianRule.rule n))
        (CyclicRecursion.free ht (WickRule.rule hτ hf hX hS hw)))
  have hv (i : ℕ) : φ (S i * S i) = 1 := WickChain.variance (hw i) hτ
  refine IntegratedRisk.comparison φ.toLinearMap X (fun _ => sq_nonneg _) ?_
    (ScoreRegularity.integrable φ X (fun j => S j)) ?_ hne
  · intro u
    rw [← sub_nonneg,← PredictionDistance.energy φ X (fun j => S j)
      (fun j => hs j) (fun j => hv j)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro u _ R hR
    exact PredictorProbability.possible φ X S u hτ ht hx hs hv hm hR

end
end Microstates.EntropyComparison
