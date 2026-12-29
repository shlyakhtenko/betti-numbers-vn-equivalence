import CStarAbsorption.VonNeumannBoundedSupremum
import CStarAbsorption.PositiveTailApproximants
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals

/-! Internal positive tail suprema and their normal-trace estimates. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem positiveTail_exists_lub (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ∃ S : V.toStarSubalgebra, IsLUB (Set.range (positiveTailApprox a n)) S ∧
      ‖S.val‖ ≤ 1 ∧ ∀ ξ,
      Tendsto (fun m => (positiveTailApprox a n m).val ξ) atTop (𝓝 (S.val ξ)) :=
  vonNeumann_exists_bounded_strong_lub V (positiveTailApprox a n)
    (positiveTailApprox_mono a ha n) 1 (by norm_num)
    (fun m => positiveTailApprox_norm_le a n m)

noncomputable def positiveTailEnvelope (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) (n : ℕ) : V.toStarSubalgebra :=
  Classical.choose (positiveTail_exists_lub V a ha n)

theorem positiveTailEnvelope_spec (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    IsLUB (Set.range (positiveTailApprox a n)) (positiveTailEnvelope V a ha n) ∧
      ‖(positiveTailEnvelope V a ha n).val‖ ≤ 1 ∧ ∀ ξ,
      Tendsto (fun m => (positiveTailApprox a n m).val ξ) atTop
        (𝓝 ((positiveTailEnvelope V a ha n).val ξ)) :=
  Classical.choose_spec (positiveTail_exists_lub V a ha n)


theorem positiveTailEnvelope_nonneg (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    0 ≤ positiveTailEnvelope V a ha n :=
  (positiveTailApprox_nonneg a n 0).trans
    ((positiveTailEnvelope_spec V a ha n).1.1 (Set.mem_range_self 0))

theorem positiveTailEnvelope_antitone (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) :
    Antitone (positiveTailEnvelope V a ha) := by
  intro n k hnk
  apply (positiveTailEnvelope_spec V a ha k).1.2
  rintro _ ⟨m, rfl⟩
  exact (positiveTailApprox_antitone a ha m hnk).trans
    ((positiveTailEnvelope_spec V a ha n).1.1 (Set.mem_range_self m))


theorem positiveTailEnvelope_dominates (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i)
    (n i : ℕ) (hni : n ≤ i) (hnorm : ‖a i‖ ≤ 1) :
    a i ≤ positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n := by
  have h := (positiveTailEnvelope_spec V a ha n).1.1 (Set.mem_range_self (i + 1))
  exact (positiveTailApprox_dominates a ha n i (i + 1) hni (Nat.lt_succ_self i) hnorm).trans
    (add_le_add h h)

open scoped ComplexOrder in
theorem positiveTailEnvelope_trace_le (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) (n : ℕ) (r : ℝ)
    (hr : ∀ m, (∑ i ∈ Finset.Ico n m, τ.positiveMap (a i)).re ≤ r) :
    (τ.positiveMap (positiveTailEnvelope V a ha n)).re ≤ r := by
  apply le_of_tendsto ((Complex.continuous_re.tendsto _).comp
    (hnormal _ _ (positiveTailApprox_nonneg a n) (positiveTailApprox_mono a ha n)
      (positiveTailEnvelope_spec V a ha n).1))
  exact Eventually.of_forall (fun m =>
    (Complex.le_def.mp (positiveResolventEnvelope_sum_trace_le τ a (Finset.Ico n m)
      (fun i _ => ha i))).1.trans (hr m))


theorem nonneg_sum_Ico_le_tsum_sub (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : Summable f) (n m : ℕ) :
    ∑ i ∈ Finset.Ico n m, f i ≤ (∑' i, f i) - ∑ i ∈ Finset.range n, f i := by
  by_cases h : n ≤ m
  · simpa only [Finset.sum_Ico_eq_sub _ h] using
      sub_le_sub_right (hs.sum_le_tsum (Finset.range m) (fun i _ => hf i))
        (∑ i ∈ Finset.range n, f i)
  · simpa only [Finset.Ico_eq_empty_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h)),
      Finset.sum_empty] using
      sub_nonneg.mpr (hs.sum_le_tsum (Finset.range n) (fun i _ => hf i))


open scoped ComplexOrder in
theorem positiveTailEnvelope_trace_tendsto_zero (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable (fun i => (τ.positiveMap (a i)).re)) :
    Tendsto (fun n => (τ.positiveMap (positiveTailEnvelope V a ha n)).re) atTop (𝓝 0) := by
  have hf (i : ℕ) : 0 ≤ (τ.positiveMap (a i)).re :=
    (Complex.nonneg_iff.mp (τ.positiveMap.map_nonneg (ha i))).1
  have he (n m : ℕ) : (∑ i ∈ Finset.Ico n m, τ.positiveMap (a i)).re =
      ∑ i ∈ Finset.Ico n m, (τ.positiveMap (a i)).re :=
    map_sum Complex.reAddGroupHom (fun i => τ.positiveMap (a i)) (Finset.Ico n m)
  have hb (n : ℕ) : (τ.positiveMap (positiveTailEnvelope V a ha n)).re ≤
      (∑' i, (τ.positiveMap (a i)).re) - ∑ i ∈ Finset.range n, (τ.positiveMap (a i)).re :=
    positiveTailEnvelope_trace_le V τ hnormal a ha n _ (fun m =>
      (he n m).le.trans (nonneg_sum_Ico_le_tsum_sub _ hf hs n m))
  exact squeeze_zero (fun n => (Complex.nonneg_iff.mp
    (τ.positiveMap.map_nonneg (positiveTailEnvelope_nonneg V a ha n))).1) hb (by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' i, (τ.positiveMap (a i)).re)).sub
          hs.hasSum.tendsto_sum_nat)

end CStarAbsorption
