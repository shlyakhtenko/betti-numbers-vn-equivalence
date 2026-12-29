import Microstates.FCHarmonic
import Microstates.StageFactor
import Microstates.Stabilization

namespace Microstates.FCCenter
open Complementation FreeICC FCHarmonic MinimalTrace Stabilization
noncomputable section
variable {G : Type*} [Group G]

abbrev Z (G : Type*) [Group G] := ↥(Subalgebra.center ℂ (M G))

def coefficients (G : Type*) [Group G] : Z G →ₗ[ℂ] (finiteClasses G → ℂ) where
  toFun x k := x.val.val (groupDelta 1) k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supported (a : Z G) {k : G} (h : k ∉ finiteClasses G) :
    a.val.val (groupDelta 1) k = 0 := by
  apply StageFactor.concentrated _ _ k h
  intro g
  have he := Subalgebra.mem_center_iff.mp a.property (CutColumn.unit g)
  have ha : leftRegular g (a.val.val (groupDelta 1)) =
      a.val.val (leftRegular g (groupDelta 1)) :=
    congrArg (fun b : M G => b.val (groupDelta 1)) he
  rw [leftRegular_delta,mul_one,groupVonNeumann_apply_delta a.val.property g] at ha
  exact ha.symm

theorem injective (G : Type*) [Group G] : Function.Injective (coefficients G) := by
  intro a b e
  apply Subtype.ext
  apply Subtype.ext
  apply groupVonNeumann_ext a.val.property b.val.property
  apply lp.ext
  funext k
  by_cases h : k ∈ finiteClasses G
  · exact congrFun e ⟨k,h⟩
  rw [supported a h,supported b h]

theorem finite (h : (finiteClasses G).Finite) : FiniteDimensional ℂ (Z G) := by
  letI := h.fintype
  exact FiniteDimensional.of_injective (coefficients G) (injective G)

theorem reduction [Group.FG G] (h : Betti.betaOne G ≠ 0) : FiniteDimensional ℂ (Z G) := by
  apply finite
  exact Classical.byContradiction fun hi => h (vanishing hi)

end
end Microstates.FCCenter
