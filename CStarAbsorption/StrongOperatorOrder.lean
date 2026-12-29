import CStarAbsorption.HeadAmplificationStrongContinuity
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Positivity and operator inequalities pass to strong limits. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem strong_limit_nonneg {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : I → H →L[ℂ] H) (S : H →L[ℂ] H) (l : Filter I) [NeBot l]
    (hpos : ∀ᶠ i in l, 0 ≤ T i)
    (hlim : ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 (S ξ))) : 0 ≤ S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex]
  intro ξ
  have hi : Tendsto (fun i => inner ℂ (T i ξ) ξ) l (𝓝 (inner ℂ (S ξ) ξ)) :=
    (hlim ξ).inner tendsto_const_nhds
  have hp : ∀ᶠ i in l,
      ((inner ℂ (T i ξ) ξ).re : ℂ) = inner ℂ (T i ξ) ξ ∧
        0 ≤ (inner ℂ (T i ξ) ξ).re := by
    filter_upwards [hpos] with i hi
    exact (ContinuousLinearMap.isPositive_iff_complex _).mp
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hi) ξ
  constructor
  · exact (isClosed_eq (Complex.continuous_ofReal.comp Complex.continuous_re)
      continuous_id).mem_of_tendsto hi (hp.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (Complex.continuous_re.continuousAt.tendsto.comp hi)
      (hp.mono fun _ h => h.2)

theorem strong_limit_le {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : I → H →L[ℂ] H) (S R : H →L[ℂ] H) (l : Filter I) [NeBot l]
    (hbound : ∀ᶠ i in l, T i ≤ R)
    (hlim : ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 (S ξ))) : S ≤ R := by
  rw [← sub_nonneg]
  apply strong_limit_nonneg (fun i => R - T i) (R - S) l
    (hbound.mono fun _ h => sub_nonneg.mpr h)
  intro ξ
  simpa only [ContinuousLinearMap.sub_apply] using
    (tendsto_const_nhds (x := R ξ)).sub (hlim ξ)

theorem le_strong_limit {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : I → H →L[ℂ] H) (S R : H →L[ℂ] H) (l : Filter I) [NeBot l]
    (hbound : ∀ᶠ i in l, R ≤ T i)
    (hlim : ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 (S ξ))) : R ≤ S := by
  rw [← sub_nonneg]
  apply strong_limit_nonneg (fun i => T i - R) (S - R) l
    (hbound.mono fun _ h => sub_nonneg.mpr h)
  intro ξ
  simpa only [ContinuousLinearMap.sub_apply] using
    (hlim ξ).sub (tendsto_const_nhds (x := R ξ))

theorem monotone_strong_limit_isLUB {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (S : H →L[ℂ] H) (hmono : Monotone T)
    (hlim : ∀ ξ, Tendsto (fun i => T i ξ) atTop (𝓝 (S ξ))) :
    IsLUB (Set.range T) S := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact le_strong_limit T S (T i) atTop
      ((eventually_ge_atTop i).mono fun j hj => hmono hj) hlim
  · intro R hR
    exact strong_limit_le T S R atTop
      (Eventually.of_forall fun i => hR (Set.mem_range_self i)) hlim

end CStarAbsorption
