import CStarAbsorption.PositiveTailEnvelope
import CStarAbsorption.MomentCutoff

/-! Faithfulness turns vanishing traces of decreasing positive operators into strong convergence. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem antitone_positive_trace_tendsto_zero_strong (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (T : ℕ → V.toStarSubalgebra) (hpos : ∀ n, 0 ≤ T n) (hanti : Antitone T)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ n, ‖(T n).val‖ ≤ R)
    (htrace : Tendsto (fun n => (τ.positiveMap (T n)).re) atTop (𝓝 0)) :
    ∀ ξ, Tendsto (fun n => (T n).val ξ) atTop (𝓝 0) := by
  obtain ⟨S, hS, _, hlim⟩ := vonNeumann_exists_bounded_strong_lub V (fun n => -T n)
    (fun _ _ h => neg_le_neg (hanti h)) R hR (fun n => by
      change ‖-(T n).val‖ ≤ R
      simpa only [norm_neg] using hbound n)
  have hnonpos : S ≤ 0 := hS.2 (by
    rintro _ ⟨n, rfl⟩
    exact neg_nonpos.mpr (hpos n))
  have hlow (n : ℕ) : -S ≤ T n := by
    simpa only [neg_neg] using neg_le_neg (hS.1 (Set.mem_range_self n))
  have ht : (τ.positiveMap (-S)).re ≤ 0 :=
    ge_of_tendsto htrace (Eventually.of_forall fun n =>
      (Complex.le_def.mp (τ.positiveMap.monotone (hlow n))).1)
  have hz : -S = 0 := by
    by_contra hne
    exact (not_lt_of_ge ht)
      (faithfulState_strict_positive τ (-S) (neg_nonneg.mpr hnonpos) hne)
  have hSzero : S = 0 := neg_eq_zero.mp hz
  exact fun ξ => by simpa [hSzero] using (hlim ξ).neg

theorem positiveTailEnvelope_strong_tendsto_zero (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i)
    (hs : Summable (fun i => (τ.positiveMap (a i)).re)) :
    ∀ ξ, Tendsto (fun n => (positiveTailEnvelope V a ha n).val ξ) atTop (𝓝 0) :=
  antitone_positive_trace_tendsto_zero_strong V τ (positiveTailEnvelope V a ha)
    (positiveTailEnvelope_nonneg V a ha) (positiveTailEnvelope_antitone V a ha)
    1 (by norm_num) (fun n => (positiveTailEnvelope_spec V a ha n).2.1)
    (positiveTailEnvelope_trace_tendsto_zero V τ hnormal a ha hs)

end CStarAbsorption
