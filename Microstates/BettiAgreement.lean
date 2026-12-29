import Microstates.RestrictionBetti
import Microstates.Betti

namespace Microstates.BettiAgreement
open Complementation FreeComplements FiniteRestriction Coboundary MatrixTrace RestrictionBetti
  GeneratorChange Kernel
open scoped ENNReal Classical
noncomputable section
attribute [local instance] Dimension.boundary_hasProjection RelatorSpace.hasProjection
  Dimension.harmonic_hasProjection
variable {G F I : Type} [Group G] [Fintype F] [Fintype I]
    (q : FreeGroup F →* G) (f : FreeGroup I →* G)

theorem full (hq : Function.Surjective q) :
    (space (tuple q)).topologicalClosure = RelatorSpace.space q ↑q.ker := by
  apply le_antisymm
  · refine (space _).topologicalClosure_minimal ?_ (RelatorSpace.closed _ _)
    rintro _ ⟨c,hc,rfl⟩
    exact values_mem q hc
  · intro x hx
    obtain ⟨c,⟨hc,he⟩,_⟩ := (RelatorSpace.mem_iff q _ hq
      (Subgroup.normalClosure_eq_self q.ker).symm x).mp hx
    exact Submodule.le_topologicalClosure (space (tuple q)) ⟨c,hc,PiLp.ext he⟩

theorem attained (hq : Function.Surjective q) :
    localRank q = ENNReal.ofReal (Dimension.firstBetti q) := by
  have eq : (space (tuple q)).topologicalClosure.starProjection = projection q ↑q.ker :=
    Submodule.starProjection_inj.mpr (full q hq)
  rw [localRank,eq,Dimension.split q _ hq (Subgroup.normalClosure_eq_self q.ker).symm,
    tr_add,add_sub_cancel_left]
  rfl

theorem bound (hq : Function.Surjective q) :
    tr (space (tuple f)).topologicalClosure.starProjection ≤ tr (projection q ↑q.ker) := by
  choose w hw using fun i => hq (f (FreeGroup.of i))
  let D := changeMap q w
  have hD : Rectangular.Equivariant D := GeneratorChange.intertwine q w
  have sub : space (tuple f) ≤ D.range := by
    rintro _ ⟨c,hc,rfl⟩
    exact ⟨_,change_values q f w hw hc⟩
  have hker : (RelatorSpace.space q ↑q.ker)ᗮ ≤ D.ker := by
    intro x hx
    change rows q w ((RelatorSpace.space q ↑q.ker).starProjection x) = 0
    have hx0 : (RelatorSpace.space q ↑q.ker).starProjection x = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      exact hx
    rw [hx0,map_zero]
  have hs : D.kerᗮ ≤ RelatorSpace.space q ↑q.ker := by
    simpa only [Submodule.orthogonal_orthogonal] using Submodule.orthogonal_le hker
  refine (tr_mono (Submodule.starProjection_le_starProjection_iff.mpr
    (Submodule.topologicalClosure_mono sub))).trans ?_
  rw [RangeTrace.tr_range hD]
  exact tr_mono (Submodule.starProjection_le_starProjection_iff.mpr hs)

theorem finite [Finite f.range] : localRank f = 0 := by
  letI := Fintype.ofFinite f.range
  rw [zero_iff]
  rintro _ ⟨c,hc,rfl⟩
  apply Submodule.le_topologicalClosure
  refine ⟨StageCocycle.primitive f.range c,?_⟩
  apply PiLp.ext
  intro i
  exact (StageCocycle.inner f.range hc ⟨f (FreeGroup.of i),FreeGroup.of i,rfl⟩).symm

theorem formula (hq : Function.Surjective q) :
    beta G = ENNReal.ofReal (Dimension.firstBetti q) := by
  apply le_antisymm _ ((attained q hq).symm.trans_le (RestrictionBetti.le q))
  refine iSup_le fun J => iSup_le fun _ => iSup_le fun r => ?_
  rcases finite_or_infinite r.range with hf | hi
  · rw [finite r]; exact bot_le
  · letI : Infinite G := Infinite.of_injective _ (Subtype.val_injective (p := (· ∈ r.range)))
    rw [localRank,(RestrictionBoundary.dimension r).2]
    apply ENNReal.ofReal_le_ofReal
    have h := bound q r hq
    rw [Dimension.dimension q _ hq (Subgroup.normalClosure_eq_self q.ker).symm] at h
    linarith

theorem agrees (G : Type) [Group G] [Group.FG G] :
    beta G = ENNReal.ofReal (Betti.betaOne G) := by
  obtain ⟨J,hJ,p,hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  letI := Fintype.ofFinite J
  rw [Betti.betaOne_eq p hp]
  exact formula p hp

end
end Microstates.BettiAgreement
