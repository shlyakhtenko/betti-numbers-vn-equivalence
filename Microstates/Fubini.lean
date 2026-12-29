import Microstates.Regular

/-! Fubini for two Hilbert sums, used to switch between the regular
representation with multiplicity and the crossed product coordinates. -/

namespace Microstates.Fubini

open Complementation
noncomputable section

abbrev Fibres (I J : Type*) := lp (fun _ : I => GroupHilbert J) 2

variable {I J : Type*}

theorem mass (v : Fibres I J) : HasSum (fun i => ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) v

theorem transpose_mass (v : Fibres I J) :
    HasSum (fun p : J × I => ‖v p.2 p.1‖ ^ 2) (‖v‖ ^ 2) := by
  have hs : Summable (fun p : I × J => ‖v p.1 p.2‖ ^ 2) := by
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (Regular.square_sum (v i)).summable, ?_⟩
    simp_rw [(Regular.square_sum _).tsum_eq]
    exact (mass v).summable
  have he : (∑' p : I × J, ‖v p.1 p.2‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [hs.tsum_prod]
    simp_rw [(Regular.square_sum _).tsum_eq]
    exact (mass v).tsum_eq
  exact (Equiv.prodComm J I).hasSum_iff.mpr (he ▸ hs.hasSum)

def column (v : Fibres I J) (j : J) : GroupHilbert I :=
  ⟨fun i => v i j, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (transpose_mass v).summable.prod_factor j⟩

theorem column_mass (v : Fibres I J) :
    HasSum (fun j => ‖column v j‖ ^ 2) (‖v‖ ^ 2) :=
  (transpose_mass v).prod_fiberwise fun j => Regular.square_sum (column v j)

def transpose (v : Fibres I J) : Fibres J I :=
  ⟨column v, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (column_mass v).summable⟩

def swap (I J : Type*) : Fibres I J ≃ₗᵢ[ℂ] Fibres J I where
  toFun := transpose
  invFun := transpose
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((mass (transpose x)).unique (column_mass x))

theorem swap_apply (v : Fibres I J) (j : J) (i : I) : swap I J v j i = v i j := rfl

end
end Microstates.Fubini
