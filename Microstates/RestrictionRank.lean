import Microstates.FiniteRestriction

namespace Microstates.RestrictionRank
open Complementation FreeComplements StageCoordinates Rectangular MatrixTrace
  FiniteRestriction ContinuousLinearMap
noncomputable section
variable {G F : Type} [Group G] [Fintype F] (D : Subgroup G) [Fintype D]
local notation "H" => GroupHilbert G
local notation "W" => PiLp 2 (fun _ : Option (Fin 6) => H)
local notation "V" => PiLp 2 (fun _ : F => H)

theorem bound (n : ℕ) (h : Fintype.card D = 2^n) (T : W →L[ℂ] V)
    (he : Equivariant T) :
    tr (T.comp (proj D)).range.topologicalClosure.starProjection ≤ 1 + 6 * ((2 : ℝ)^n)⁻¹ := by
  have ha := he.comp ((equivariant_iff_inAlgebra _).mpr (StageCoordinates.algebra D))
  have eq : adjoint (proj D) = proj D := (projection D).1
  have hs : ∀ v, proj D (adjoint (T.comp (proj D)) v) = adjoint (T.comp (proj D)) v := by
    intro v
    rw [adjoint_comp,eq,comp_apply,← ContinuousLinearMap.mul_apply,(projection D).2]
  have r := StageRank.bound D n h _ (adjoint_equivariant ha) hs
  refine (tr_mono (Submodule.starProjection_le_starProjection_iff.mpr ?_)).trans r
  rw [← ContinuousLinearMap.orthogonal_range,Submodule.orthogonal_orthogonal_eq_closure]

theorem estimate (n : ℕ) (h : Fintype.card D = 2^n)
    (A : Subgroup G) [Fintype A] (x : Fin 6 → G) (hDA : D ≤ A)
    (hx : ∀ d : D, ∀ i, Commute (d : G) (x i)) (y : F → G)
    (hy : ∀ i, y i ∈ Subgroup.closure ((A : Set G) ∪ Set.range x)) :
    tr (space y).topologicalClosure.starProjection ≤ 1 + 6 * ((2 : ℝ)^n)⁻¹ := by
  choose t ht et using fun i => row A x (y i) (hy i)
  let T : W →L[ℂ] V :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => H)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi t)
  have he : Equivariant T := by
    intro a ha v
    exact PiLp.ext fun i => ht i a ha v
  have sub : space y ≤ (T.comp (proj D)).range := by
    rintro _ ⟨c,hc,rfl⟩
    refine ⟨coords A x c,?_⟩
    change T (proj D (coords A x c)) = _
    rw [supported D A x hDA hx hc]
    exact PiLp.ext fun i => et i c hc
  exact (tr_mono (Submodule.starProjection_le_starProjection_iff.mpr
    (Submodule.topologicalClosure_mono sub))).trans (bound D n h T he)

end
end Microstates.RestrictionRank
