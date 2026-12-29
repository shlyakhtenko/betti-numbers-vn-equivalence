import Complementation.Operator.GroupHilbert

/-! # Coordinate permutations on the concrete group Hilbert space -/

namespace Complementation

noncomputable def hilbertReindex {G : Type*} (e : G ≃ G) (ξ : GroupHilbert G) :
    GroupHilbert G :=
  ⟨fun g => ξ (e.symm g), memℓp_gen (e.symm.summable_iff.mpr
    ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp ξ)))⟩

theorem hilbertReindex_apply {G : Type*} (e : G ≃ G) (ξ : GroupHilbert G) (g : G) :
    hilbertReindex e ξ g = ξ (e.symm g) := rfl

theorem hilbertReindex_norm {G : Type*} (e : G ≃ G) (ξ : GroupHilbert G) :
    ‖hilbertReindex e ξ‖ = ‖ξ‖ := by
  simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal), hilbertReindex_apply]
  exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
    (e.symm.tsum_eq (fun i : G => ‖ξ i‖ ^ (2 : ENNReal).toReal))

noncomputable def hilbertPermutation {G : Type*} (e : G ≃ G) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert G where
  toFun := hilbertReindex e
  invFun := hilbertReindex e.symm
  left_inv ξ := lp.ext (funext (fun g => by simp [hilbertReindex_apply]))
  right_inv ξ := lp.ext (funext (fun g => by simp [hilbertReindex_apply]))
  map_add' _ _ := lp.ext (funext (fun _ => rfl))
  map_smul' _ _ := lp.ext (funext (fun _ => rfl))
  norm_map' := hilbertReindex_norm e

theorem hilbertPermutation_apply {G : Type*} (e : G ≃ G) (ξ : GroupHilbert G) (g : G) :
    hilbertPermutation e ξ g = ξ (e.symm g) := rfl

theorem hilbertPermutation_trans {G : Type*} (e f : G ≃ G) (ξ : GroupHilbert G) :
    hilbertPermutation (e.trans f) ξ = hilbertPermutation f (hilbertPermutation e ξ) :=
  lp.ext (funext (fun _ => rfl))

theorem hilbertPermutation_refl {G : Type*} (ξ : GroupHilbert G) :
    hilbertPermutation (Equiv.refl G) ξ = ξ := lp.ext (funext (fun _ => rfl))

theorem hilbertPermutation_delta {G : Type*} (e : G ≃ G) (g : G) :
    hilbertPermutation e (groupDelta g) = groupDelta (e g) := by
  classical
  apply lp.ext
  exact funext (fun h => by simp [hilbertPermutation_apply, groupDelta_eq_single,
    lp.single_apply, Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply])

end Complementation
