import FreeComplements.Operator.RecurrenceUniqueness
import FreeComplements.Operator.IntegerCosets
import FreeComplements.Operator.SubgroupInjectivity

/-!
# Kernel conjugation and the exact integer-coset convolution formula

The actual group-ring component formula and extreme-coefficient injectivity
transport used in blueprint AZ04, with finite-window uniqueness for kernel vectors.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

def kernelConjugation (φ : G →* Multiplicative ℤ) (g : G) : φ.ker ≃* φ.ker where
  toFun k := ⟨g * (k : G) * g⁻¹, by
    change φ (g * (k : G) * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show φ (k : G) = 1 from k.property]
    simp⟩
  invFun k := ⟨g⁻¹ * (k : G) * g, by
    change φ (g⁻¹ * (k : G) * g) = 1
    rw [map_mul, map_mul, map_inv, show φ (k : G) = 1 from k.property]
    simp⟩
  left_inv k := Subtype.ext (by change g⁻¹ * (g * (k : G) * g⁻¹) * g = (k : G); group)
  right_inv k := Subtype.ext (by change g * (g⁻¹ * (k : G) * g) * g⁻¹ = (k : G); group)
  map_mul' k l := Subtype.ext (by
    change g * ((k : G) * (l : G)) * g⁻¹ = (g * (k : G) * g⁻¹) * (g * (l : G) * g⁻¹)
    group)

theorem kernelConjugation_apply (φ : G →* Multiplicative ℤ) (g : G) (k : φ.ker) :
    (kernelConjugation φ g k : G) = g * (k : G) * g⁻¹ := rfl

theorem kernelConjugation_symm_apply (φ : G →* Multiplicative ℤ) (g : G) (k : φ.ker) :
    ((kernelConjugation φ g).symm k : G) = g⁻¹ * (k : G) * g := rfl

theorem groupRingConvolution_equiv {H : Type*} [Group H] (e : G ≃* H) (p : G →₀ ℂ) :
    (groupHilbertCongr e.toEquiv).conjStarAlgEquiv (groupRingConvolution p) =
      groupRingConvolution (p.mapDomain e) := by
  rw [groupRingConvolution_mapDomain, groupRingConvolution, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [map_smul, groupHilbertCongr_conj]

theorem groupRingConvolution_equiv_injective_iff {H : Type*} [Group H]
    (e : G ≃* H) (p : G →₀ ℂ) :
    Function.Injective (groupRingConvolution (p.mapDomain e)) ↔
      Function.Injective (groupRingConvolution p) := by
  rw [← groupRingConvolution_equiv]
  let U := groupHilbertCongr e.toEquiv
  constructor
  · intro h ξ η he
    apply U.injective
    apply h
    simpa only [U, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] using
      congrArg U he
  · intro h ξ η he
    apply U.symm.injective
    apply h
    apply U.injective
    exact he

theorem kernelConjugation_convolution_injective (φ : G →* Multiplicative ℤ) (g : G)
    (p : φ.ker →₀ ℂ) (hp : Function.Injective (groupRingConvolution p)) :
    Function.Injective (groupRingConvolution (p.mapDomain (kernelConjugation φ g))) :=
  (groupRingConvolution_equiv_injective_iff _ _).mpr hp

theorem integerCosetSlice_left_kernel (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (r : ℤ) (k : φ.ker) :
    integerCosetSlice φ t ht (leftRegularOperator (k : G) ξ) r =
      leftRegularOperator (kernelConjugation φ (t ^ (-r)) k)
        (integerCosetSlice φ t ht ξ r) := by
  apply lp.ext
  funext h
  change ξ ((k : G)⁻¹ * (t ^ r * (h : G))) =
    ξ (t ^ r * ((t ^ (-r) * (k : G) * (t ^ (-r))⁻¹)⁻¹ * (h : G)))
  rw [zpow_neg]
  group

theorem integerCosetSlice_left_monomial (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (r j : ℤ) (k : φ.ker) :
    integerCosetSlice φ t ht (leftRegularOperator ((k : G) * t ^ j) ξ) r =
      leftRegularOperator (kernelConjugation φ (t ^ (-r)) k)
        (integerCosetSlice φ t ht ξ (r - j)) := by
  rw [leftRegularOperator_mul, ContinuousLinearMap.mul_apply,
    integerCosetSlice_left_kernel, integerCosetSlice_left_zpow]

noncomputable def integerCosetSliceLinear (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (r : ℤ) :
    GroupHilbert G →ₗ[ℂ] GroupHilbert φ.ker where
  toFun ξ := integerCosetSlice φ t ht ξ r
  map_add' _ _ := lp.ext (funext (fun _ => rfl))
  map_smul' _ _ := lp.ext (funext (fun _ => rfl))

theorem integerCosetSliceLinear_apply (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (r : ℤ) (ξ : GroupHilbert G) :
    integerCosetSliceLinear φ t ht r ξ = integerCosetSlice φ t ht ξ r := rfl

theorem integerCosetSlice_coefficient (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (p : φ.ker →₀ ℂ) (ξ : GroupHilbert G) (r j : ℤ) :
    integerCosetSlice φ t ht
      (groupRingConvolution (p.mapDomain (fun k : φ.ker => (k : G) * t ^ j)) ξ) r =
    groupRingConvolution (p.mapDomain (kernelConjugation φ (t ^ (-r))))
      (integerCosetSlice φ t ht ξ (r - j)) := by
  change integerCosetSliceLinear φ t ht r _ = _
  rw [groupRingConvolution_mapDomain, groupRingConvolution_mapDomain]
  simp only [Finsupp.sum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_sum, map_smul, integerCosetSliceLinear_apply, integerCosetSlice_left_monomial]

theorem groupRingConvolution_sum {I : Type*} (s : Finset I) (p : I → G →₀ ℂ) :
    groupRingConvolution (∑ i ∈ s, p i) = ∑ i ∈ s, groupRingConvolution (p i) :=
  map_sum (Finsupp.linearCombination ℂ (leftRegularOperator (G := G))) _ _

theorem integerCosetSlice_polynomial (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (q : ℤ → φ.ker →₀ ℂ) (s : Finset ℤ)
    (ξ : GroupHilbert G) (r : ℤ) :
    integerCosetSlice φ t ht
      (groupRingConvolution
        (∑ j ∈ s, (q j).mapDomain (fun k : φ.ker => (k : G) * t ^ j)) ξ) r =
      ∑ j ∈ s, groupRingConvolution ((q j).mapDomain (kernelConjugation φ (t ^ (-r))))
        (integerCosetSlice φ t ht ξ (r - j)) := by
  change integerCosetSliceLinear φ t ht r _ = _
  rw [groupRingConvolution_sum]
  simp only [ContinuousLinearMap.sum_apply, map_sum, integerCosetSliceLinear_apply,
    integerCosetSlice_coefficient]

theorem integerCoset_kernel_window_unique (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (q : ℤ → φ.ker →₀ ℂ) (a b : ℤ) (hab : a < b)
    (ha : Function.Injective (groupRingConvolution (q a)))
    (hb : Function.Injective (groupRingConvolution (q b))) (ξ : GroupHilbert G)
    (hξ : groupRingConvolution
      (∑ j ∈ Finset.Icc a b, (q j).mapDomain (fun k : φ.ker => (k : G) * t ^ j)) ξ = 0)
    (hwin : ∀ r : ℤ, 0 ≤ r → r < b - a → integerCosetSlice φ t ht ξ r = 0) : ξ = 0 := by
  let C : ℤ → ℤ → GroupHilbert φ.ker →+ GroupHilbert φ.ker := fun r j =>
    (groupRingConvolution ((q j).mapDomain
      (kernelConjugation φ (t ^ (-r))))).toLinearMap.toAddMonoidHom
  have hrec (r : ℤ) : ∑ j ∈ Finset.Icc a b,
      C r j (integerCosetSlice φ t ht ξ (r - j)) = 0 := by
    have h := congrArg (integerCosetSliceLinear φ t ht r) hξ
    simp only [integerCosetSliceLinear_apply] at h
    rw [integerCosetSlice_polynomial] at h
    exact h.trans (map_zero (integerCosetSliceLinear φ t ht r))
  have hs := recurrence_window_uniqueness C (integerCosetSlice φ t ht ξ) a b hab hrec
    (fun r => kernelConjugation_convolution_injective φ (t ^ (-r)) (q a) ha)
    (fun r => kernelConjugation_convolution_injective φ (t ^ (-r)) (q b) hb) hwin
  apply integerCosetSlice_ext φ t ht
  intro r
  have h := congrFun hs r
  simpa only [← integerCosetSliceLinear_apply, map_zero] using h

end FreeComplements
