import Microstates.Fubini

namespace Microstates.CosetFibres
open Complementation Fubini
noncomputable section
variable {G H I : Type*} (e : G × I ≃ H)

theorem unpack_mass (v : GroupHilbert H) :
    HasSum (fun p : G × I => ‖v (e p)‖ ^ 2) (‖v‖ ^ 2) :=
  e.hasSum_iff.mpr (Regular.square_sum v)

def slice (v : GroupHilbert H) (g : G) : GroupHilbert I :=
  ⟨fun i => v (e (g,i)), by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (unpack_mass e v).summable.prod_factor g⟩

def unpack (v : GroupHilbert H) : Fibres I G :=
  swap G I ⟨slice e v,by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact ((unpack_mass e v).prod_fiberwise fun g => Regular.square_sum (slice e v g)).summable⟩

theorem pack_mass (v : Fibres I G) :
    HasSum (fun h => ‖v (e.symm h).2 (e.symm h).1‖ ^ 2) (‖v‖ ^ 2) :=
  e.symm.hasSum_iff.mpr (transpose_mass v)

def pack (v : Fibres I G) : GroupHilbert H :=
  ⟨fun h => v (e.symm h).2 (e.symm h).1,by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact (pack_mass e v).summable⟩

def equiv : Fibres I G ≃ₗᵢ[ℂ] GroupHilbert H where
  toFun := pack e
  invFun := unpack e
  left_inv v := by
    apply lp.ext
    funext i
    apply lp.ext
    funext g
    change v (e.symm (e (g,i))).2 (e.symm (e (g,i))).1 = _
    rw [e.symm_apply_apply]
  right_inv v := by
    apply lp.ext
    funext h
    change v (e (e.symm h)) = _
    rw [e.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Regular.square_sum (pack e x)).unique (pack_mass e x))

theorem apply_pair (v : Fibres I G) (g : G) (i : I) :
    equiv e v (e (g,i)) = v i g := by
  change v (e.symm (e (g,i))).2 (e.symm (e (g,i))).1 = _
  rw [e.symm_apply_apply]

end
end Microstates.CosetFibres
