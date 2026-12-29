import Microstates.ChaosParseval
import Microstates.SplitDistribution

/-! Parseval identifies the mass at infinity once the degree recursion is proved. -/
namespace Microstates.ChaosDefect
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosParseval SplitCounts SplitDistribution FirstSplit
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : A →ₗ[ℂ] H)

theorem difference (D : Submodule ℂ A) (v : H) (hv : ‖v‖ = 1) :
    ‖v - proj J D v‖^2 = 1 - energy J D v := by
  have ho : inner ℂ (v - proj J D v) (proj J D v) = 0 :=
    Submodule.starProjection_inner_eq_zero v _ (Submodule.starProjection_apply_mem _ v)
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_cancel, hv, one_mul, ← sq, ← sq] at e
  exact eq_sub_of_add_eq e.symm

variable [DecidableEq I] (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))
    (ht : FaithfulTrace τ) (hs : Increments τ W S)
    {G L : Type*} [Group G] [Fintype L] (c : L → G → Complementation.GroupHilbert G)
    (U : ℝ → G → A)

def mass (n : ℕ) (g : G) (t : ℝ) :=
  ENNReal.ofReal (energy J (layer S t n) (J (U t g)))

include hJ ht hs in
theorem missing (g : G) (t : ℝ) (hv : ‖J (U t g)‖ = 1)
    (he : ∀ n, mass (S := S) J U n g t = prob c n g t) :
    explosion c g t = ENNReal.ofReal (‖J (U t g) - proj J (allLayers S t) (J (U t g))‖^2) := by
  have hh := byDegree J hJ ht hs t (J (U t g))
  rw [difference J _ _ hv, ENNReal.ofReal_sub _ (show 0 ≤ energy J (allLayers S t) (J (U t g)) from sq_nonneg _), ENNReal.ofReal_one,
    ← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (f := fun n => energy J (layer S t n) (J (U t g)))
      (fun _ => sq_nonneg _) hh.summable]
  unfold explosion
  exact congrArg (1 - ·) (tsum_congr fun n => (he n).symm)

include hJ ht hs in
theorem recovery (g : G) (t : ℝ) (hv : ‖J (U t g)‖ = 1)
    (he : ∀ n, mass (S := S) J U n g t = prob c n g t) :
    explosion c g t = 0 ↔ J (U t g) ∈ ((allLayers S t).map J).topologicalClosure := by
  have hz (x : ℝ) : x^2 ≤ 0 ↔ x^2 = 0 := ⟨fun h => le_antisymm h (sq_nonneg x), fun h => h.le⟩
  rw [missing J hJ ht hs c U g t hv he, ENNReal.ofReal_eq_zero,
    hz, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]
  exact Submodule.starProjection_eq_self_iff

end
end Microstates.ChaosDefect
