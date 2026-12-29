import Mathlib.GroupTheory.GroupAction.Quotient
import CStarAbsorption.ProductAmplification
import CStarAbsorption.GroupHilbertCongr
namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]
abbrev SubgroupOrbit (H : Subgroup G) := Quotient (MulAction.orbitRel H G)

theorem subgroupOrbit_mk_mul (H : Subgroup G) (h : H) (g : G) :
    (Quotient.mk'' ((h : G) * g) : SubgroupOrbit H) = Quotient.mk'' g := by
  apply Quotient.sound
  exact ⟨h, rfl⟩

theorem subgroupOrbit_coordinates_injective (H : Subgroup G) :
    Function.Injective (fun p : H × SubgroupOrbit H => (p.1 : G) * p.2.out) := by
  rintro ⟨h, q⟩ ⟨k, r⟩ he
  have hq := congrArg (fun g : G => (Quotient.mk'' g : SubgroupOrbit H)) he
  simp only [subgroupOrbit_mk_mul, Quotient.out_eq'] at hq
  subst r
  have hk : h = k := Subtype.ext (mul_right_cancel he)
  exact congrArg (fun x : H => (x, q)) hk

theorem subgroupOrbit_coordinates_surjective (H : Subgroup G) :
    Function.Surjective (fun p : H × SubgroupOrbit H => (p.1 : G) * p.2.out) := by
  intro g
  let q : SubgroupOrbit H := Quotient.mk'' g
  have he : (Quotient.mk'' g : SubgroupOrbit H) = Quotient.mk'' q.out :=
    (Quotient.out_eq' q).symm
  have ho := Quotient.exact he
  obtain ⟨h, hh⟩ := ho
  exact ⟨(h, q), hh⟩

noncomputable def subgroupCoordinates (H : Subgroup G) : H × SubgroupOrbit H ≃ G :=
  Equiv.ofBijective (fun p => (p.1 : G) * p.2.out)
    ⟨subgroupOrbit_coordinates_injective H, subgroupOrbit_coordinates_surjective H⟩

theorem subgroupCoordinates_apply (H : Subgroup G) (p : H × SubgroupOrbit H) :
    subgroupCoordinates H p = (p.1 : G) * p.2.out := rfl

noncomputable def subgroupHilbertSplit (H : Subgroup G) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert (H × SubgroupOrbit H) :=
  groupHilbertCongr (subgroupCoordinates H).symm

theorem subgroupHilbertSplit_apply (H : Subgroup G) (ξ : GroupHilbert G)
    (p : H × SubgroupOrbit H) : subgroupHilbertSplit H ξ p = ξ ((p.1 : G) * p.2.out) := rfl

theorem subgroupHilbertSplit_intertwines (H : Subgroup G) (h : H) (ξ : GroupHilbert G) :
    subgroupHilbertSplit H (leftRegularOperator (h : G) ξ) =
      productAmplification (leftRegularOperator h) (subgroupHilbertSplit H ξ) := by
  apply lp.ext
  funext p
  change ξ ((h : G)⁻¹ * ((p.1 : G) * p.2.out)) = ξ (((h⁻¹ * p.1 : H) : G) * p.2.out)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

theorem subgroupHilbertSplit_finite_sum (H : Subgroup G) {J : Type*}
    (s : Finset J) (a : J → H) (c : J → ℂ) (ξ : GroupHilbert G) :
    subgroupHilbertSplit H ((∑ j ∈ s, c j • leftRegularOperator (a j : G)) ξ) =
      productAmplificationHom H (SubgroupOrbit H)
        (∑ j ∈ s, c j • leftRegularOperator (a j)) (subgroupHilbertSplit H ξ) := by
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg (fun z => c j • z) (subgroupHilbertSplit_intertwines H (a j) ξ)
theorem subgroup_regular_sum_norm_le (H : Subgroup G) {J : Type*}
    (s : Finset J) (a : J → H) (c : J → ℂ) :
    ‖∑ j ∈ s, c j • leftRegularOperator (a j : G)‖ ≤
      ‖∑ j ∈ s, c j • leftRegularOperator (a j)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  calc
    ‖(∑ j ∈ s, c j • leftRegularOperator (a j : G)) ξ‖ =
        ‖subgroupHilbertSplit H ((∑ j ∈ s, c j • leftRegularOperator (a j : G)) ξ)‖ :=
      ((subgroupHilbertSplit H).norm_map _).symm
    _ ≤ _ := by
      rw [subgroupHilbertSplit_finite_sum]
      simpa only [(subgroupHilbertSplit H).norm_map] using
        productAmplificationVector_norm_le (∑ j ∈ s, c j • leftRegularOperator (a j))
          (subgroupHilbertSplit H ξ)
end FreeComplements
