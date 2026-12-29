import Microstates.Fubini
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Fibrewise changes of basis in a Hilbert direct sum. -/
namespace Microstates.FibreUnitary

open Fubini Complementation
noncomputable section

variable {G I : Type*}
local notation "H" => GroupHilbert I
local notation "D" => Fibres G I
variable (u : G → (GroupHilbert I ≃ₗᵢ[ℂ] GroupHilbert I))

def act (x : D) : D := ⟨fun g => u g (x g), by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map]
  exact (mass x).summable⟩

def change : D ≃ₗᵢ[ℂ] D where
  toFun := act u
  invFun := act (fun i => (u i).symm)
  left_inv x := lp.ext (funext fun i => (u i).symm_apply_apply (x i))
  right_inv x := lp.ext (funext fun i => (u i).apply_symm_apply (x i))
  map_add' x y := lp.ext (funext fun i => map_add (u i) (x i) (y i))
  map_smul' z x := lp.ext (funext fun i => map_smul (u i) z (x i))
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖act u x‖ ^ 2 = ‖x‖ ^ 2
    rw [← (mass (act u x)).tsum_eq, ← (mass x).tsum_eq]
    exact tsum_congr fun i => congrArg (· ^ 2) ((u i).norm_map (x i))

def transform := (swap I G).trans (change u)

theorem transform_apply (v : Fibres I G) (g : G) :
    transform u v g = u g (swap I G v g) := rfl

theorem transform_symm (v : D) (i : I) (g : G) :
    (transform u).symm v i g = (u g).symm (v g) i := rfl

end
end Microstates.FibreUnitary
