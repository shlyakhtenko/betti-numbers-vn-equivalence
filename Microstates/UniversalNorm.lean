import Microstates.CyclicModel
import Microstates.Maximal

/-!
# The universal norm on the complex group ring

Each vector sees only a cyclic representation. Its small model gives a
coordinate of the bounded product defining the maximal group algebra.
This bounds the norm on any complex Hilbert space, including spaces in
larger universes.
-/

namespace Microstates.UniversalNorm

open Maximal
open scoped ENNReal Microstates.ProductOrder Pointwise

noncomputable section
universe u v

variable {G : Type u} [Group G]

set_option synthInstance.maxHeartbeats 80000

theorem norm_eval_le (i : Rep G) (a : ↥(full G)) : ‖eval i a‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a.val i

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 560000 in
/-- No universe or dimension restriction is imposed on the representation. -/
theorem norm_sum_le (ρ : G →* H ≃ₗᵢ[ℂ] H) (s : Finset G) (c : G → ℂ) :
    ‖∑ g ∈ s, c g • (ρ g : H →L[ℂ] H)‖ ≤ ‖∑ g ∈ s, c g • unitaryRep g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨K, n, ip, cm, π, y, e, hy, he⟩ := CyclicModel.exists_model ρ x
  have hn : ‖y‖ = ‖x‖ := by
    rw [← e.norm_map y]
    change ‖(e y).val‖ = _
    rw [hy]
  let i : Rep G := {
    H := K
    nt := ⟨y, 0, fun h => (norm_ne_zero_iff.mpr hx) (hn.symm.trans (by rw [h, norm_zero]))⟩
    ρ := π }
  let a := ∑ g ∈ s, c g • unitaryRep g
  let z : K := eval i a y
  have hz : z = ∑ g ∈ s, c g • π g y := by
    change eval i (∑ g ∈ s, c g • unitaryRep g) y = _
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      eval_unitaryRep_apply]
    rfl
  have hval : (e z).val = (∑ g ∈ s, c g • (ρ g : H →L[ℂ] H)) x := by
    rw [hz, map_sum, Submodule.coe_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, Submodule.coe_smul, he, hy, ContinuousLinearMap.smul_apply]
    rfl
  rw [← hval, ← hn]
  change ‖e z‖ ≤ ‖a‖ * ‖y‖
  rw [e.norm_map]
  exact ((eval i a).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (norm_eval_le i a) (norm_nonneg _))

/-- Products and adjoints of the group generators stay in the diagonal copy. -/
theorem adjoin_eq_span (G : Type u) [Group G] :
    (StarAlgebra.adjoin ℂ (Set.range (diagonal (G := G)))).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (diagonal (G := G))) := by
  let d : G →* lp (Op (G := G)) ∞ :=
    (full G).subtype.toMonoidHom.comp unitaryRep
  have hs : star (Set.range d) ⊆ Set.range d := by
    intro x hx
    change star x ∈ Set.range d at hx
    obtain ⟨g, hg⟩ := hx
    have hstar : star (d g) = d g⁻¹ :=
      congrArg Subtype.val (star_unitaryRep g)
    exact ⟨g⁻¹, by rw [← hstar, hg, star_star]⟩
  rw [StarAlgebra.adjoin_eq_span]
  change Submodule.span ℂ (↑(Submonoid.closure (Set.range d ∪ star (Set.range d))) : Set (lp (Op (G := G)) ∞)) = _
  rw [Set.union_eq_self_of_subset_right hs, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  rfl

/-- The linear span of the group unitaries is norm dense. -/
theorem dense_span (G : Type u) [Group G] :
    Dense (Submodule.span ℂ (Set.range (unitaryRep (G := G))) : Set ↥(full G)) := by
  let f : ↥(full G) →ₗ[ℂ] lp (Op (G := G)) ∞ := (full G).toSubalgebra.toSubmodule.subtype
  let V := Submodule.span ℂ (Set.range (unitaryRep (G := G)))
  have h : V.map f = Submodule.span ℂ (Set.range (diagonal (G := G))) := by
    unfold V
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  intro x
  rw [closure_subtype]
  change x.val ∈ closure (V.map f : Set _)
  rw [h, ← adjoin_eq_span]
  exact x.property

end

end Microstates.UniversalNorm
