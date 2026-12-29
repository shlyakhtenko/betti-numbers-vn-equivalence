import Microstates.Dimension

/-!
# Vanishing of the first ℓ²-Betti number for finite groups

Averaging the cocycle identity produces a primitive, so the full space of
cocycles already equals the range of the coboundary operator. This also
covers the trivial group and the empty generating tuple.
-/

namespace Microstates.FiniteBetti

open Complementation FreeComplements RelatorSpace Coboundary Dimension

variable {G I : Type*} [Group G] [Finite G]

/-- The negative average of a regular cocycle realizes it as a coboundary. -/
theorem is_coboundary {c : G → GroupHilbert G} (hc : IsRegularCocycle c) :
    ∃ x : GroupHilbert G, ∀ g, c g = leftRegular g x - x := by
  letI := Fintype.ofFinite G
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨-((Fintype.card G : ℂ)⁻¹ • ∑ h, c h), fun g => ?_⟩
  have hs : ∑ h, c (g * h) = ∑ h, c h :=
    Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
  simp_rw [hc g] at hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, ← map_sum] at hs
  rw [map_neg, map_smul, neg_sub_neg, ← smul_sub,
    sub_eq_iff_eq_add.mpr hs.symm, inv_smul_smul₀ hn]

variable (q : FreeGroup I →* G) (hq : Function.Surjective q)
include hq

theorem space_eq_range : space q ↑q.ker = (boundary q).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c, ⟨hc, hvals⟩, _⟩ := (mem_iff q _ hq
      (Subgroup.normalClosure_eq_self q.ker).symm x).mp hx
    obtain ⟨y, hy⟩ := is_coboundary hc
    refine ⟨y, PiLp.ext fun i => ?_⟩
    exact (hy (q (FreeGroup.of i))).symm.trans (hvals i)
  · rintro _ ⟨x, rfl⟩
    exact mem_space q _ hq (Subgroup.normalClosure_eq_self q.ker).symm x

variable [Fintype I]

theorem harmonic_eq_bot : harmonic q = ⊥ := by
  have heq : space q ↑q.ker = closureRange q := by
    refine le_antisymm ?_ (Coboundary.subset q _ hq (Subgroup.normalClosure_eq_self q.ker).symm)
    rw [space_eq_range q hq]
    exact Submodule.le_topologicalClosure _
  rw [harmonic, heq, Submodule.inf_orthogonal_eq_bot]

theorem vanishes : Dimension.firstBetti q = 0 := by
  letI := Dimension.harmonic_hasProjection q
  have h := Submodule.starProjection_inj.mpr (harmonic_eq_bot q hq)
  rw [firstBetti, h, Submodule.starProjection_bot, MatrixTrace.tr_zero]

end Microstates.FiniteBetti
