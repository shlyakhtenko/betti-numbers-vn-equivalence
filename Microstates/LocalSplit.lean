import Microstates.TraceTriangle
import Microstates.BlockProduct

namespace Microstates.LocalSplit
open CStarAbsorption NormedSpace SplitRefinement BlockProduct
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)

def cost : ℕ → ℝ
  | 0 => 0
  | k+1 => 2 * (cost k + 1)

def partialSum (X : ℕ → A) (k : ℕ) := ∑ i ∈ Finset.range k, X i

omit [PartialOrder A] [StarOrderedRing A] in
theorem skew (X : ℕ → A) (h : ∀ i, X i ∈ skewAdjoint A) (k : ℕ) :
    partialSum X k ∈ skewAdjoint A := sum_mem (fun i _ => h i)

theorem bound (X : ℕ → A) (h : ∀ i, X i ∈ skewAdjoint A) (k : ℕ) (r : ℝ)
    (hr : ∀ i < k, ‖X i‖ * ‖partialSum X i‖ ≤ r) :
    ‖τ.positiveMap (product (fun i => exp (X i)) k * star (exp (partialSum X k))) - 1‖ ≤
      cost k * (‖tr τ‖ * (2*r)^2) := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have he (i) := exp_mem_unitary_of_mem_skewAdjoint (h i)
  have hs (i) := exp_mem_unitary_of_mem_skewAdjoint (skew X h i)
  induction k with
  | zero => simp [product,partialSum,cost,τ.normalized]
  | succ k ih =>
    have old := ih (fun i hi => hr i (by omega))
    have hq := SplitTrace.quartic (tr τ) τ.tracial (h k) (skew X h k)
    have h1 : tr τ 1 = 1 := τ.normalized
    rw [h1] at hq
    have es : partialSum X (k+1) = X k + partialSum X k := by
      rw [partialSum,Finset.sum_range_succ,add_comm]; rfl
    have q : ‖τ.positiveMap (exp (X k) * exp (partialSum X k) *
        star (exp (partialSum X (k+1)))) - 1‖ ≤ ‖tr τ‖ * (2*r)^2 := by
      rw [es,star_exp,skewAdjoint.mem_iff.mp (add_mem (h k) (skew X h k))]
      exact hq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
          (hr k k.lt_succ_self) (by norm_num)) 2) (norm_nonneg _))
    refine (TraceTriangle.triangle τ (unit _ he (k+1)) (mul_mem (he k) (hs k)) (hs (k+1))).trans ?_
    rw [product,star_mul,τ.tracial _ (star (exp (partialSum X k)) * star (exp (X k))),
      mul_assoc (star (exp (partialSum X k))),← mul_assoc (star (exp (X k))),
      (Unitary.mem_iff.mp (he k)).1,one_mul,τ.tracial (star (exp (partialSum X k))),cost]
    linarith

end
end Microstates.LocalSplit
