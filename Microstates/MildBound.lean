import Microstates.MildSum

namespace Microstates.MildBound
open CStarAbsorption BlockProduct BlockPast SplitRefinement NormedSpace MildDamping MildOrthogonal
  FreeConjugation MildSum
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem orth_sum (Y : ℕ → A) (ho : ∀ i j, i < j → inner ℂ (J (Y i)) (J (Y j)) = 0)
    (n : ℕ) (r : ℝ) (hy : ∀ i < n, ‖Y i‖ ≤ r) :
    ‖J (∑ i ∈ Finset.range n, Y i)‖ ≤ Real.sqrt (n * (‖embedding τ‖ * r)^2) := by
  rw [map_sum]
  apply Real.le_sqrt_of_sq_le
  rw [pythagoras (fun i => J (Y i)) ho]
  refine (Finset.sum_le_sum (s := Finset.range n) (g := fun _ => (‖embedding τ‖ * r)^2)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (((embedding τ).le_opNorm (Y i)).trans
      (mul_le_mul_of_nonneg_left (hy i (Finset.mem_range.mp hi)) (norm_nonneg _))) 2)).trans ?_
  simp

theorem drift_sum (Y : ℕ → A) (n : ℕ) (r : ℝ) (hy : ∀ i < n, ‖Y i‖ ≤ r) :
    ‖J (∑ i ∈ Finset.range n, Y i)‖ ≤ ‖embedding τ‖ * (n * r) := by
  refine ((embedding τ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => r)
    (fun i hi => hy i (Finset.mem_range.mp hi))).trans ?_)
  simp

def error (n : ℕ) (a b : ℝ) :=
  Real.sqrt (n * (‖embedding τ‖ * ((1 + ‖tr τ‖) * b^2 + a*b))^2) +
    ‖embedding τ‖ * (n * (‖tr τ‖ * b^3 + a^2))

set_option maxHeartbeats 1200000 in
theorem estimate [Nontrivial A] (D : Option I → StarSubalgebra ℂ A)
    (hf : Free τ.positiveMap.toLinearMap D) (B : ℕ → Set (Option I))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (X : ℕ → A) (hx : ∀ i, X i ∈ block τ D (B i)) (hz : ∀ i, τ.positiveMap (X i) = 0)
    (hs : ∀ i, X i ∈ skewAdjoint A) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, τ.positiveMap (X i * X i) = -2*(a:ℂ))
    (hb : ∀ i, ‖X i‖ ≤ b) (w : ℕ → ℂ) (hw : ∀ i, w i = w (i+1) * decay a)
    (hc : ∀ i ≤ n, ‖w i‖ ≤ 1) :
    ‖J (w n • partialU X n - w 0 • (1:A) - integral X w n)‖ ≤ error τ n a b := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hu (i : ℕ) : ‖partialU X i‖ = 1 :=
    CStarRing.norm_of_mem_unitary (SplitRefinement.unit (fun k => exp (X k))
      (fun k => exp_mem_unitary_of_mem_skewAdjoint (hs k)) i)
  have hw' (i : ℕ) (h : i < n) (x : A) : ‖w (i+1) • x‖ ≤ ‖x‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc _ h)
  rw [telescope τ X a w n hw,map_add]
  refine (norm_add_le _ _).trans (add_le_add (orth_sum τ _ (fun _ _ h =>
    MildOrthogonal.orthogonal τ D hf B hd X hx hz a (fun k => w (k+1)) h) n _ ?_)
    (drift_sum τ _ n _ ?_))
  · intro i hi
    refine (hw' i hi _).trans ((norm_mul_le _ _).trans ?_)
    rw [hu,mul_one]
    exact (MildDamping.bound τ (hs i) (hz i) ha).trans
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
        (by positivity)) (mul_le_mul_of_nonneg_left (hb i) ha))
  · intro i hi
    refine (hw' i hi _).trans ?_
    rw [norm_smul,hu,mul_one]
    exact (mean_error τ (hs i) (hz i) ha (hv i)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hb i) 3) (norm_nonneg _)) _)

end
end Microstates.MildBound
