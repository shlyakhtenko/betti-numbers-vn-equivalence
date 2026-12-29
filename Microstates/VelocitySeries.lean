import Microstates.InverseVelocity

namespace Microstates.VelocitySeries
open Complementation DiagonalNoise InverseVelocity
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

theorem component (g : G) (j : Fin m) :
    HasSum (fun h : G => c j g h • basic (j,h⁻¹))
      (PiLp.single 2 j (vector c g j) : W) := by
  have h := (Equiv.inv G).hasSum_iff.mpr (groupHilbert_hasSum (vector c g j))
  have e (a : G) : vector c g j ((Equiv.inv G) a) = c j g a := by
    change c j g (a⁻¹)⁻¹ = _
    rw [inv_inv]
  have a := (ContinuousLinearMap.adjoint (PiLp.proj 2 (𝕜 := ℂ)
    (fun _ : Fin m => GroupHilbert G) j)).hasSum h
  simp only [Function.comp_def,e,map_smul,Blocks.adjoint_proj_apply] at a
  exact a

theorem total (g : G) :
    HasSum (fun h : G => ∑ j, c j g h • basic (j,h⁻¹)) (vector c g) := by
  have a := hasSum_sum (s := Finset.univ) fun j _ => component c g j
  rw [Blocks.sum_single] at a
  exact a

end Microstates.VelocitySeries
