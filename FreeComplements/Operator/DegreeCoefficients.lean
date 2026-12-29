import FreeComplements.Operator.ExtremeInjectivity
/-!
# Exact degree coefficients for finite group polynomials

The algebraic degree splitting for blueprint AZ05. Coefficients are restrictions
along the actual injective map k ↦ k * t^j, not abstract decomposition data.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

theorem degreeMonomial_injective (φ : G →* Multiplicative ℤ) (t : G) (j : ℤ) :
    Function.Injective (fun k : φ.ker => (k : G) * t ^ j) := by
  intro k l h
  exact Subtype.ext (mul_right_cancel h)

noncomputable def degreeCoefficient (φ : G →* Multiplicative ℤ) (t : G)
    (p : G →₀ ℂ) (j : ℤ) : φ.ker →₀ ℂ :=
  p.comapDomain (fun k => (k : G) * t ^ j) (degreeMonomial_injective φ t j).injOn

theorem degreeCoefficient_apply (φ : G →* Multiplicative ℤ) (t : G)
    (p : G →₀ ℂ) (j : ℤ) (k : φ.ker) :
    degreeCoefficient φ t p j k = p ((k : G) * t ^ j) := rfl

theorem degreeMonomial_range (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (j : ℤ) (g : G) :
    g ∈ Set.range (fun k : φ.ker => (k : G) * t ^ j) ↔ φ g = Multiplicative.ofAdd j := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [map_mul, show φ (k : G) = 1 from k.property,
      integerCoset_zpow_degree φ t ht, one_mul]
  · intro h
    have hk : g * t ^ (-j) ∈ φ.ker := by
      change φ (g * t ^ (-j)) = 1
      rw [map_mul, h, integerCoset_zpow_degree φ t ht]
      simp
    exact ⟨⟨g * t ^ (-j), hk⟩, by simp [zpow_neg, mul_assoc]⟩
theorem degreeCoefficient_mapDomain (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (p : G →₀ ℂ) (j : ℤ) :
    (degreeCoefficient φ t p j).mapDomain (fun k : φ.ker => (k : G) * t ^ j) =
      p.filter (fun g => φ g = Multiplicative.ofAdd j) := by
  classical
  ext g
  by_cases hg : φ g = Multiplicative.ofAdd j
  · obtain ⟨k, rfl⟩ := (degreeMonomial_range φ t ht j g).mpr hg
    rw [Finsupp.mapDomain_apply (degreeMonomial_injective φ t j),
      degreeCoefficient_apply]
    simp only [Finsupp.filter_apply, hg, if_pos]
  · rw [Finsupp.mapDomain_notin_range _ _ ((degreeMonomial_range φ t ht j g).not.mpr hg)]
    simp only [Finsupp.filter_apply, hg, if_false]

theorem degreeCoefficient_support_card (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (p : G →₀ ℂ) (j : ℤ) :
    (degreeCoefficient φ t p j).support.card =
      (p.support.filter (fun g => φ g = Multiplicative.ofAdd j)).card := by
  classical
  have h := congrArg (fun q : G →₀ ℂ => q.support.card)
    (degreeCoefficient_mapDomain φ t ht p j)
  simpa only [Finsupp.mapDomain_support_of_injective (degreeMonomial_injective φ t j),
    Finset.card_image_of_injective _ (degreeMonomial_injective φ t j),
    Finsupp.support_filter] using h

theorem degreeCoefficient_support_card_lt (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (p : G →₀ ℂ) (j : ℤ)
    (h : ∃ g ∈ p.support, φ g ≠ Multiplicative.ofAdd j) :
    (degreeCoefficient φ t p j).support.card < p.support.card := by
  rw [degreeCoefficient_support_card φ t ht]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr h)

theorem degreeCoefficient_ne_zero (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (p : G →₀ ℂ) (j : ℤ)
    (h : ∃ g ∈ p.support, φ g = Multiplicative.ofAdd j) :
    degreeCoefficient φ t p j ≠ 0 := by
  obtain ⟨g, hg, hd⟩ := h
  obtain ⟨k, rfl⟩ := (degreeMonomial_range φ t ht j g).mpr hd
  intro hz
  have he := congrArg (fun q : φ.ker →₀ ℂ => q k) hz
  exact (Finsupp.mem_support_iff.mp hg) he

theorem degreeCoefficient_expansion (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (p : G →₀ ℂ) (s : Finset ℤ)
    (hs : ∀ g ∈ p.support, Multiplicative.toAdd (φ g) ∈ s) :
    p = ∑ j ∈ s, (degreeCoefficient φ t p j).mapDomain
      (fun k : φ.ker => (k : G) * t ^ j) := by
  classical
  ext g
  simp only [degreeCoefficient_mapDomain φ t ht, Finsupp.finsetSum_apply,
    Finsupp.filter_apply]
  change p g = ∑ j ∈ s, if Multiplicative.toAdd (φ g) = j then p g else 0
  by_cases hg : p g = 0
  · simp [hg]
  · simp [Finset.sum_ite_eq, hs g (Finsupp.mem_support_iff.mpr hg)]

end FreeComplements
