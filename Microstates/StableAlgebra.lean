import Microstates.StableCenter

namespace Microstates.StableAlgebra
open StableCenter Stabilization MinimalTrace Complementation ContinuousLinearMap
noncomputable section
variable {G : Type*} [Group G]

def ambient (G : Type*) [Group G] : VonNeumannAlgebra (Space G) where
  toStarSubalgebra := algebra G
  centralizer_centralizer' := by simp [Stabilization.algebra]

def base (G : Type*) [Group G] : Stable G := put 0 1

theorem finite (h : FiniteDimensional ℂ (FCCenter.Z G)) :
    FiniteDimensional ℂ (Subalgebra.center ℂ (Stable G)) :=
  FiniteDimensional.of_injective (compress G) (injective G)

theorem adj (G : Type*) [Group G] : star (base G) = base G := by
  apply Subtype.ext
  change star ((inc 0).comp ((1 : GroupHilbert G →L[ℂ] GroupHilbert G).comp (adjoint (inc 0)))) = _
  rw [star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint,adjoint_one,comp_assoc]
  rfl

theorem idem (G : Type*) [Group G] : base G * base G = base G := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change inc 0 (adjoint (inc 0) (inc 0 (adjoint (inc 0) x))) = inc 0 (adjoint (inc 0) x)
  rw [cancel]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
theorem full (t : Stable G) (hc : t ∈ Subalgebra.center ℂ (Stable G)) (hn : t ≠ 0) :
    t*base G ≠ 0 := by
  intro h
  apply hn
  have e : (⟨t,hc⟩ : Center G) = 0 := by
    apply injective G
    rw [(compress G).map_zero]
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have eq := congrArg (fun a : Stable G => a.val (inc 0 x)) h
    change t.val (inc 0 (adjoint (inc 0) (inc 0 x))) = 0 at eq
    rw [cancel] at eq
    change adjoint (inc 0) (t.val (inc 0 x)) = 0
    rw [eq,map_zero]
  exact congrArg Subtype.val e

end
end Microstates.StableAlgebra
