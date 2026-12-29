import Microstates.Vanishing
import Microstates.Residual

namespace Microstates.Presentation
open Examples StageIdentification
abbrev F := FreeGroup (Fin 2)

theorem fg : Group.FG F :=
  Group.fg_iff_exists_freeGroup_hom_surjective_finite.mpr
    ⟨Fin 2,inferInstance,MonoidHom.id F,Function.surjective_id⟩

theorem kernel : (MonoidHom.id F).ker = Subgroup.normalClosure (∅ : Set F) := by
  apply le_antisymm
  · intro g hg
    change g = 1 at hg
    rw [hg]
    exact Subgroup.one_mem _
  · apply Subgroup.normalClosure_le_normal
    exact Set.empty_subset _

theorem presented : Presented F :=
  ⟨2,MonoidHom.id F,∅,Function.surjective_id,Set.finite_empty,kernel⟩

theorem sofic : Sofic.IsSofic F := by
  letI := Residual.free (Fin 2)
  apply Sofic.of_lef
  apply LocalModels.of_residually_finite_models
  intro s _
  exact ⟨F,inferInstance,inferInstance,id,Set.injOn_id s,fun _ _ _ _ _ => rfl⟩

attribute [local instance] Microstates.RelatorSpace.hasProjection
set_option maxHeartbeats 1000000 in
theorem rank [Group.FG F] : Betti.betaOne F = 1 := by
  have hi : Function.Injective (fun n : ℤ => (FreeGroup.of (0 : Fin 2)) ^ n) := by
    intro m n he
    have eq := congrArg (fun x => (FreeICC.coord (0 : Fin 2) x).toAdd) he
    simpa only [FreeICC.coord_power,ite_true] using eq
  letI : Infinite F := Infinite.of_injective _ hi
  let q := MonoidHom.id F
  have h := Betti.trace_formula q ∅ Function.surjective_id kernel
  have hp : Kernel.projection q ∅ = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    unfold Kernel.projection
    apply Submodule.starProjection_eq_self_iff.mpr
    exact (RelatorSpace.mem_iff_fox _ _).mpr (by simp)
  rw [hp,MatrixTrace.tr_one,Fintype.card_fin] at h
  norm_num at h
  linarith

/-- The ordinary isomorphism case of the vanishing assertion in Theorem A. -/
def Invariance : Prop :=
  ∀ (L M : Type) [Group L] [Group M] [Group.FG L] [Group.FG M],
    Presented L → Presented M → Sofic.IsSofic L → Sofic.IsSofic M →
    Nonempty (Iso L M) → Betti.betaOne L = 0 → Betti.betaOne M = 0

theorem exclude (inv : Invariance) (L : Type) [Group L] (h : Common L)
    (fgL : Group.FG L) : ¬ Presented L := by
  letI := fg
  letI := fgL
  intro hp
  have eq := inv L F hp presented h.sofic sofic h.factor (Vanishing.beta h.zero)
  rw [rank] at eq
  exact one_ne_zero eq

end Microstates.Presentation
