import Microstates.MildOrthogonal
import Microstates.TraceSequence

namespace Microstates.MartingaleSum
open CStarAbsorption MildOrthogonal
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem orthogonal {W : ℕ → StarSubalgebra ℂ A} (hm : Monotone W)
    (X Y : ℕ → A) (w : ℕ → ℂ) (hx : ∀ i, X i ∈ W (i+1)) (hy : ∀ i, Y i ∈ W i)
    (hz : ∀ i, ∀ d ∈ W i, τ.positiveMap (d * X i) = 0) (n : ℕ) :
    ‖J (∑ i ∈ Finset.range n, w i • (X i * Y i))‖^2 =
      ∑ i ∈ Finset.range n, ‖J (w i • (X i * Y i))‖^2 := by
  rw [map_sum]
  apply pythagoras (fun i => J (w i • (X i * Y i)))
  intro i j hij
  have hi : w i • (X i * Y i) ∈ W j :=
    (W j).smul_mem (mul_mem (hm hij (hx i)) (hm hij.le (hy i))) _
  rw [traceHilbertInclusion_inner]
  change τ.positiveMap (star (w i • (X i * Y i)) * (w j • (X j * Y j))) = 0
  rw [mul_smul_comm,map_smul, ← mul_assoc, τ.tracial, ← mul_assoc,
    hz j _ (mul_mem (hy j) (star_mem hi)),smul_zero]

theorem bound {W : ℕ → StarSubalgebra ℂ A} (hm : Monotone W)
    (X Y : ℕ → A) (w : ℕ → ℂ) (hx : ∀ i, X i ∈ W (i+1)) (hy : ∀ i, Y i ∈ W i)
    (hz : ∀ i, ∀ d ∈ W i, τ.positiveMap (d * X i) = 0) (n : ℕ)
    {M r : ℝ} (hX : ∀ i, ‖X i‖ ≤ M) (hY : ∀ i < n, ‖J (Y i)‖ ≤ r)
    (hw : ∀ i < n, ‖w i‖ ≤ 1) :
    ‖J (∑ i ∈ Finset.range n, w i • (X i * Y i))‖^2 ≤ n * (M*r)^2 := by
  rw [orthogonal τ hm X Y w hx hy hz n]
  have hb (i : ℕ) (hi : i < n) : ‖J (w i • (X i * Y i))‖ ≤ M*r := by
    rw [map_smul,norm_smul,← traceHilbertRepresentation_inclusion]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw i hi)).trans
      (((traceHilbertRepresentation τ (X i)).le_opNorm _).trans ?_)
    exact mul_le_mul ((traceHilbertRepresentation_norm τ _).le.trans (hX i)) (hY i hi)
      (norm_nonneg _) ((norm_nonneg _).trans (hX i))
  refine (Finset.sum_le_sum (s := Finset.range n) (g := fun _ => (M*r)^2)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hb i (Finset.mem_range.mp hi)) 2)).trans ?_
  simp

end
end Microstates.MartingaleSum
