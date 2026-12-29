import Microstates.DoubledTest

namespace Microstates.PositiveMatrix
open Complementation PositiveRelators RelatorSpace MatrixTrace
attribute [local instance] Microstates.Regular.regularAction Microstates.RelatorSpace.hasProjection
noncomputable section
variable {m k n : ℕ} {G : Type} [Group G]
abbrev W (G : Type) (n : ℕ) := PiLp 2 (fun _ : Fin n => GroupHilbert G)

def op (A : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)) : W G n →L[ℂ] W G k :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => GroupHilbert G)).symm.toContinuousLinearMap.comp
    (IntegralRows.operator A)

theorem trace (D : Submodule ℂ (W G n)) [D.HasOrthogonalProjection] :
    tr D.starProjection =
    ∑ i : Fin n, ‖D.starProjection (PiLp.single 2 i (groupDelta (1 : G)))‖^2 := by
  have h : star D.starProjection * D.starProjection = D.starProjection := by
    rw [isStarProjection_starProjection.isSelfAdjoint.star_eq,
      isStarProjection_starProjection.isIdempotentElem.eq]
  conv => lhs; rw [← h,tr_star_mul_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ => by rw [Blocks.block_apply]

omit [Group G] in
theorem congr_projection {U V : Submodule ℂ (W G n)} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (he : U = V) : U.starProjection = V.starProjection := by
  subst V
  rfl

variable (q : FreeGroup (Fin m) →* G)

theorem realize {r : Fin k → List (Fin (m+m))} (hr : DoubledTest.Tests q r) :
    ∃ A : Matrix (Fin k) (Fin (m+m)) (MonoidAlgebra ℤ G),
      (∀ (x : W G (m+m)) i, op A x i = Cocycle.fox (doubled q) x.ofLp (word (r i))) ∧
      (op A).ker = space (doubled q) ↑(doubled q).ker := by
  choose a ha using IntegralRows.fox_row (doubled q)
  let A := Matrix.of (fun i => a (word (r i)))
  have h (x : W G (m+m)) (i : Fin k) :
      op A x i = Cocycle.fox (doubled q) x.ofLp (word (r i)) := ha _ x
  refine ⟨A,h,?_⟩
  ext x
  rw [hr.2]
  change op A x = 0 ↔ _
  exact ⟨fun e i => (h x i).symm.trans (congrArg (fun y : W G k => y i) e),
    fun e => PiLp.ext fun i => (h x i).trans (e i)⟩

theorem rank [Infinite G] [Group.FG G] (hq : Function.Surjective q)
    {T : W G (m+m) →L[ℂ] W G k}
    (he : T.ker = space (doubled q) ↑(doubled q).ker) :
    (∑ i : Fin (m+m), ‖T.kerᗮ.starProjection (PiLp.single 2 i (groupDelta (1 : G)))‖^2) =
      ((m+m : ℕ) : ℝ) - (1 + Betti.betaOne G) := by
  rw [← trace,Submodule.starProjection_orthogonal',tr_sub,tr_one,Fintype.card_fin,
    congr_projection he]
  exact congrArg (fun a : ℝ => ((m+m : ℕ) : ℝ) - a)
    (Betti.trace_formula (doubled q) _ (onto q hq) (Subgroup.normalClosure_eq_self _).symm)

end
end Microstates.PositiveMatrix
