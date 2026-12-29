import FreeComplements.Operator.KernelConjugation
import FreeComplements.Operator.CosetRestriction

/-!
# Injective extreme coefficients force ambient convolution injectivity

The final assembly of blueprint AZ04: the integer window is a finite-coset
restriction, its restriction to the convolution kernel is injective, and AZ03
forces that closed right-invariant kernel to vanish.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

theorem integerCoset_distinct (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (r s : ℤ)
    (h : (t ^ r)⁻¹ * t ^ s ∈ φ.ker) : r = s := by
  change φ ((t ^ r)⁻¹ * t ^ s) = 1 at h
  rw [map_mul, map_inv, integerCoset_zpow_degree φ t ht,
    integerCoset_zpow_degree φ t ht] at h
  change -r + s = 0 at h
  omega

theorem integerCoset_quotient_infinite (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) : Infinite (G ⧸ φ.ker) := by
  apply Infinite.of_injective (fun r : ℤ => (t ^ r : G ⧸ φ.ker))
  intro r s h
  exact integerCoset_distinct φ t ht r s (QuotientGroup.eq.mp h)

noncomputable def integerCosetWindow (t : G) (d : ℤ) : Finset G := by
  classical
  exact (Finset.Ico 0 d).image (fun r : ℤ => t ^ r)

theorem integerCoset_window_distinct (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (d : ℤ) :
    ∀ x ∈ integerCosetWindow t d,
    ∀ y ∈ integerCosetWindow t d, x⁻¹ * y ∈ φ.ker → x = y := by
  classical
  intro x hx y hy h
  change x ∈ (Finset.Ico 0 d).image (fun r : ℤ => t ^ r) at hx
  change y ∈ (Finset.Ico 0 d).image (fun r : ℤ => t ^ r) at hy
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  rw [integerCoset_distinct φ t ht r s h]

theorem integerCoset_window_zero_slice (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (d : ℤ) (ξ : GroupHilbert G)
    (hz : finiteRightCosetProjection φ.ker (integerCosetWindow t d) ξ = 0)
    (r : ℤ) (hr : 0 ≤ r) (hrd : r < d) : integerCosetSlice φ t ht ξ r = 0 := by
  classical
  apply lp.ext
  funext k
  have htr : t ^ r ∈ integerCosetWindow t d :=
    Finset.mem_image.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr, hrd⟩, rfl⟩
  have hm : t ^ r * (k : G) ∈ Set.range
      (fun p : (integerCosetWindow t d) × φ.ker => (p.1 : G) * (p.2 : G)) :=
    ⟨(⟨t ^ r, htr⟩, k), rfl⟩
  have h := congrArg (fun v : GroupHilbert G => v (t ^ r * (k : G))) hz
  simpa only [finiteRightCosetProjection, coordinateProjection_apply,
    Set.indicator_of_mem hm, integerCosetSlice_apply] using h

theorem groupRingConvolution_right_commute (p : G →₀ ℂ) (h : G) :
    (groupRingConvolution p).comp (rightRegularOperator h) =
      (rightRegularOperator h).comp (groupRingConvolution p) := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [ContinuousLinearMap.comp_apply, groupRingConvolution, Finsupp.sum,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro g hg
  exact congrArg (fun v => p g • v) (regular_commute g h ξ)

theorem groupRingConvolution_kernel_right_invariant (p : G →₀ ℂ) (g : G) :
    Set.MapsTo (rightRegularOperator g) (groupRingConvolution p).ker
      (groupRingConvolution p).ker := by
  intro ξ hξ
  change groupRingConvolution p (rightRegularOperator g ξ) = 0
  have h := DFunLike.congr_fun (groupRingConvolution_right_commute p g) ξ
  change groupRingConvolution p (rightRegularOperator g ξ) =
    rightRegularOperator g (groupRingConvolution p ξ) at h
  rw [h, show groupRingConvolution p ξ = 0 from hξ, map_zero]

theorem integerCoset_window_injective_on_kernel (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (q : ℤ → φ.ker →₀ ℂ) (a b : ℤ) (hab : a < b)
    (ha : Function.Injective (groupRingConvolution (q a)))
    (hb : Function.Injective (groupRingConvolution (q b))) :
    Set.InjOn (finiteRightCosetProjection φ.ker (integerCosetWindow t (b - a)))
      (groupRingConvolution
        (∑ j ∈ Finset.Icc a b, (q j).mapDomain (fun k : φ.ker => (k : G) * t ^ j))).ker := by
  intro ξ hξ η hη he
  apply sub_eq_zero.mp
  apply integerCoset_kernel_window_unique φ t ht q a b hab ha hb
  · rw [map_sub, show groupRingConvolution _ ξ = 0 from hξ,
      show groupRingConvolution _ η = 0 from hη, sub_self]
  · intro r hr hrd
    apply integerCoset_window_zero_slice φ t ht (b - a) (ξ - η) _ r hr hrd
    rw [map_sub, he, sub_self]

theorem integerCoset_extreme_coefficients_injective (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (q : ℤ → φ.ker →₀ ℂ) (a b : ℤ) (hab : a < b)
    (ha : Function.Injective (groupRingConvolution (q a)))
    (hb : Function.Injective (groupRingConvolution (q b))) :
    Function.Injective (groupRingConvolution
      (∑ j ∈ Finset.Icc a b, (q j).mapDomain (fun k : φ.ker => (k : G) * t ^ j))) := by
  letI infiniteQuotient : Infinite (G ⧸ φ.ker) := integerCoset_quotient_infinite φ t ht
  let p := ∑ j ∈ Finset.Icc a b, (q j).mapDomain (fun k : φ.ker => (k : G) * t ^ j)
  have hk : (groupRingConvolution p).ker = ⊥ :=
    closed_invariant_subspace_finite_coset_obstruction φ.ker
      (integerCosetWindow t (b - a)) (integerCoset_window_distinct φ t ht (b - a))
      (groupRingConvolution p).ker (groupRingConvolution p).isClosed_ker
      (groupRingConvolution_kernel_right_invariant p)
      (integerCoset_window_injective_on_kernel φ t ht q a b hab ha hb)
  exact LinearMap.ker_eq_bot.mp hk

theorem groupRingConvolution_injective_of_degree_expansion (φ : G →* Multiplicative ℤ)
    (t : G) (ht : φ t = Multiplicative.ofAdd 1) (p : G →₀ ℂ)
    (q : ℤ → φ.ker →₀ ℂ) (a b : ℤ) (hab : a < b)
    (hp : p = ∑ j ∈ Finset.Icc a b, (q j).mapDomain (fun k : φ.ker => (k : G) * t ^ j))
    (ha : Function.Injective (groupRingConvolution (q a)))
    (hb : Function.Injective (groupRingConvolution (q b))) :
    Function.Injective (groupRingConvolution p) := by
  rw [hp]
  exact integerCoset_extreme_coefficients_injective φ t ht q a b hab ha hb

theorem integerCoset_window_card (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (d : ℤ) :
    (integerCosetWindow t d).card = d.toNat := by
  classical
  have hi : Function.Injective (fun r : ℤ => t ^ r) := by
    intro r s h
    have hd := congrArg φ h
    rw [integerCoset_zpow_degree φ t ht, integerCoset_zpow_degree φ t ht] at hd
    exact Multiplicative.ofAdd.injective hd
  simp only [integerCosetWindow, Finset.card_image_of_injective _ hi, Int.card_Ico, sub_zero]

end FreeComplements
