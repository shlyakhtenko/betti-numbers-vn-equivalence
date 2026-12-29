import FreeComplements.Operator.DegreeCoefficients
import Mathlib.GroupTheory.Finiteness

/-!
# Support normalization and subgroup restriction

The normalization, exact support subgroup and one-term base case used in
blueprint AZ05. Translation acts on the actual group polynomial and convolution.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

theorem groupRingConvolution_left_translate (g : G) (p : G →₀ ℂ) :
    groupRingConvolution (p.mapDomain (fun h => g * h)) =
      leftRegularOperator g * groupRingConvolution p := by
  rw [groupRingConvolution_mapDomain, groupRingConvolution, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [leftRegularOperator_mul, mul_smul_comm]

theorem groupRingConvolution_left_translate_injective_iff (g : G) (p : G →₀ ℂ) :
    Function.Injective (groupRingConvolution (p.mapDomain (fun h => g * h))) ↔
      Function.Injective (groupRingConvolution p) := by
  rw [groupRingConvolution_left_translate]
  change Function.Injective ((leftRegular g) ∘ (groupRingConvolution p)) ↔ _
  exact (leftRegular g).injective.of_comp_iff _

omit [Group G] in
theorem groupPolynomial_mapDomain_card {H : Type*} (f : G → H)
    (hf : Function.Injective f) (p : G →₀ ℂ) :
    (p.mapDomain f).support.card = p.support.card := by
  classical
  rw [Finsupp.mapDomain_support_of_injective hf, Finset.card_image_of_injective _ hf]

theorem exists_identity_support_normalization (p : G →₀ ℂ) (hp : p ≠ 0) :
    ∃ q : G →₀ ℂ, 1 ∈ q.support ∧ q.support.card = p.support.card ∧
      (Function.Injective (groupRingConvolution q) ↔
        Function.Injective (groupRingConvolution p)) := by
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hp
  refine ⟨p.mapDomain (fun h => g⁻¹ * h), ?_,
    groupPolynomial_mapDomain_card _ (Equiv.mulLeft g⁻¹).injective p,
    groupRingConvolution_left_translate_injective_iff g⁻¹ p⟩
  apply Finsupp.mem_support_iff.mpr
  have hval := Finsupp.mapDomain_apply (Equiv.mulLeft g⁻¹).injective p g
  change (p.mapDomain (fun h => g⁻¹ * h)) (g⁻¹ * g) = p g at hval
  simpa only [inv_mul_cancel] using hval.trans_ne (Finsupp.mem_support_iff.mp hg)

theorem groupPolynomial_subgroup_lift (H : Subgroup G) (p : G →₀ ℂ)
    (hp : ∀ g ∈ p.support, g ∈ H) :
    ∃ q : H →₀ ℂ, q.mapDomain H.subtype = p ∧ q.support.card = p.support.card := by
  let q := p.comapDomain H.subtype Subtype.val_injective.injOn
  have hmap : q.mapDomain H.subtype = p := by
    have hr : (p.support : Set G) ⊆ Set.range H.subtype := by
      intro g hg
      exact ⟨⟨g, hp g hg⟩, rfl⟩
    simpa only [Finsupp.embDomain_eq_mapDomain] using
      Finsupp.embDomain_comapDomain (f := ⟨H.subtype, Subtype.val_injective⟩) hr
  refine ⟨q, hmap, ?_⟩
  rw [← groupPolynomial_mapDomain_card H.subtype Subtype.val_injective q, hmap]

theorem groupPolynomial_support_closure_fg (p : G →₀ ℂ) :
    (Subgroup.closure (p.support : Set G)).FG := ⟨p.support, rfl⟩

theorem groupPolynomial_support_closure_ne_bot (p : G →₀ ℂ)
    (hp : 1 < p.support.card) : Subgroup.closure (p.support : Set G) ≠ ⊥ := by
  classical
  intro he
  have hs : p.support ⊆ {1} := by
    intro g hg
    have hm := Subgroup.subset_closure (show g ∈ (p.support : Set G) from hg)
    rw [he] at hm
    exact Finset.mem_singleton.mpr (show g = 1 from hm)
  have hc := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  omega

theorem groupRingConvolution_single (g : G) (c : ℂ) :
    groupRingConvolution (Finsupp.single g c) = c • leftRegularOperator g := by
  simp [groupRingConvolution]

theorem groupRingConvolution_single_injective (g : G) (c : ℂ) (hc : c ≠ 0) :
    Function.Injective (groupRingConvolution (Finsupp.single g c)) := by
  rw [groupRingConvolution_single]
  exact (smul_right_injective (GroupHilbert G) hc).comp (leftRegular g).injective

theorem groupRingConvolution_injective_of_card_le_one (p : G →₀ ℂ) (hp : p ≠ 0)
    (hs : p.support.card ≤ 1) : Function.Injective (groupRingConvolution p) := by
  obtain ⟨g, c, rfl⟩ := Finsupp.card_support_le_one'.mp hs
  apply groupRingConvolution_single_injective
  intro hc
  exact hp (by simp [hc])

theorem groupPolynomial_subgroup_generates (H : Subgroup G) (p : G →₀ ℂ)
    (hH : Subgroup.closure (p.support : Set G) = H) (q : H →₀ ℂ)
    (hq : q.mapDomain H.subtype = p) : Subgroup.closure (q.support : Set H) = ⊤ := by
  classical
  apply Subgroup.map_subtype_inj.mp
  rw [H.subtype.map_closure, ← MonoidHom.range_eq_map, H.range_subtype]
  have hs := congrArg (fun r : G →₀ ℂ => (r.support : Set G)) hq
  dsimp only at hs
  rw [Finsupp.mapDomain_support_of_injective H.subtype_injective, Finset.coe_image] at hs
  rw [hs, hH]

end FreeComplements
