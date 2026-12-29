import FreeComplements.Operator.SubgroupNorm

/-!
# Integer coordinates over the kernel of a degree homomorphism

The actual coset decomposition and Hilbert reindexing for blueprint AZ04,
with the coordinate convention g = t^r k.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

theorem integerCoset_zpow_degree (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (r : ℤ) :
    φ (t ^ r) = Multiplicative.ofAdd r := by
  rw [map_zpow, ht, ← ofAdd_zsmul]
  congr 1
  simp

theorem integerCoset_degree (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (r : ℤ) (k : φ.ker) :
    φ (t ^ r * (k : G)) = Multiplicative.ofAdd r := by
  rw [map_mul, integerCoset_zpow_degree φ t ht, show φ (k : G) = 1 from k.property, mul_one]

theorem integerCoset_coordinates_injective (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) :
    Function.Injective (fun p : φ.ker × ℤ => t ^ p.2 * (p.1 : G)) := by
  rintro ⟨k, r⟩ ⟨l, s⟩ he
  have hd := congrArg φ he
  simp only [integerCoset_degree φ t ht] at hd
  have hrs : r = s := Multiplicative.ofAdd.injective hd
  subst s
  have hkl : k = l := Subtype.ext (mul_left_cancel he)
  subst l
  rfl

theorem integerCoset_coordinates_surjective (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) :
    Function.Surjective (fun p : φ.ker × ℤ => t ^ p.2 * (p.1 : G)) := by
  intro g
  let r : ℤ := Multiplicative.toAdd (φ g)
  have hk : t ^ (-r) * g ∈ φ.ker := by
    change φ (t ^ (-r) * g) = 1
    rw [map_mul, integerCoset_zpow_degree φ t ht]
    simp [r]
  refine ⟨(⟨t ^ (-r) * g, hk⟩, r), ?_⟩
  change t ^ r * (t ^ (-r) * g) = g
  rw [zpow_neg, mul_inv_cancel_left]

noncomputable def integerCosetCoordinates (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) : φ.ker × ℤ ≃ G :=
  Equiv.ofBijective (fun p => t ^ p.2 * (p.1 : G))
    ⟨integerCoset_coordinates_injective φ t ht, integerCoset_coordinates_surjective φ t ht⟩

theorem integerCosetCoordinates_apply (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (k : φ.ker) (r : ℤ) :
    integerCosetCoordinates φ t ht (k, r) = t ^ r * (k : G) := rfl

noncomputable def integerCosetHilbertSplit (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert (φ.ker × ℤ) :=
  groupHilbertCongr (integerCosetCoordinates φ t ht).symm

theorem integerCosetHilbertSplit_apply (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (k : φ.ker) (r : ℤ) :
    integerCosetHilbertSplit φ t ht ξ (k, r) = ξ (t ^ r * (k : G)) := rfl

noncomputable def integerCosetSlice (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (r : ℤ) :
    GroupHilbert φ.ker := productHilbertSlice (integerCosetHilbertSplit φ t ht ξ) r

theorem integerCosetSlice_apply (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (r : ℤ) (k : φ.ker) :
    integerCosetSlice φ t ht ξ r k = ξ (t ^ r * (k : G)) := rfl

theorem integerCosetSlice_ext (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) {ξ η : GroupHilbert G}
    (h : ∀ r, integerCosetSlice φ t ht ξ r = integerCosetSlice φ t ht η r) : ξ = η := by
  apply (integerCosetHilbertSplit φ t ht).injective
  apply lp.ext
  funext p
  exact congrArg (fun v : GroupHilbert φ.ker => v p.1) (h p.2)

theorem integerCosetSlice_norm_sq_sum (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) :
    ‖ξ‖ ^ 2 = ∑' r, ‖integerCosetSlice φ t ht ξ r‖ ^ (2 : ℕ) := by
  rw [← (integerCosetHilbertSplit φ t ht).norm_map ξ]
  exact norm_sq_eq_product_slice_sum _

theorem integerCosetSlice_right (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (r : ℤ) (k : φ.ker) :
    integerCosetSlice φ t ht (rightRegularOperator (k : G) ξ) r =
      rightRegularOperator k (integerCosetSlice φ t ht ξ r) := by
  apply lp.ext
  funext h
  change rightRegular (k : G) ξ (t ^ r * (h : G)) =
    rightRegular k (integerCosetSlice φ t ht ξ r) h
  simp only [rightRegular_apply, integerCosetSlice_apply, Subgroup.coe_mul, mul_assoc]

theorem integerCosetSlice_left_zpow (φ : G →* Multiplicative ℤ) (t : G)
    (ht : φ t = Multiplicative.ofAdd 1) (ξ : GroupHilbert G) (r j : ℤ) :
    integerCosetSlice φ t ht (leftRegularOperator (t ^ j) ξ) r =
      integerCosetSlice φ t ht ξ (r - j) := by
  apply lp.ext
  funext k
  change ξ ((t ^ j)⁻¹ * (t ^ r * (k : G))) = ξ (t ^ (r - j) * (k : G))
  rw [← mul_assoc, ← zpow_neg, ← zpow_add, show -j + r = r - j by omega]

end FreeComplements
