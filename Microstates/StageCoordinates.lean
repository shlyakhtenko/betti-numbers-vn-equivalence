import Microstates.StageCocycle
import Microstates.FixedAverage
import Microstates.MatrixTrace

/-! The seven coordinates of the stage restriction in Lemma 5.4. -/
namespace Microstates.StageCoordinates
open Complementation FreeComplements StageCocycle FixedAverage Blocks MatrixTrace
noncomputable section

variable {G : Type*} [Group G] (D : Subgroup G) [Fintype D]
local notation "I" => Option (Fin 6)
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

def entry : I → Op
  | none => 1
  | some _ => avg D

def proj : W →L[ℂ] W :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => GroupHilbert G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (entry D i).comp (PiLp.proj 2 (fun _ : I => GroupHilbert G) i))

theorem apply_proj (x : W) (i : I) : proj D x i = entry D i (x i) := rfl

theorem blocks (i j : I) : block (proj D) i j = if i = j then entry D i else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [block_apply,apply_proj]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,PiLp.single_eq_same]
  · rw [if_neg h,PiLp.single_eq_of_ne _ h,map_zero]
    rfl

theorem algebra : InAlgebra (proj D) := by
  intro i j
  rw [blocks]
  split
  · cases i with
    | none => exact one_mem _
    | some => exact FixedAverage.mem D
  · exact zero_mem _

theorem projection : star (proj D) = proj D ∧ proj D * proj D = proj D := by
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rw [Blocks.apply_eq_sum,Blocks.apply_eq_sum (proj D)]
    apply Finset.sum_congr rfl
    intro j _
    rw [block_star,blocks,blocks]
    by_cases h : i = j
    · subst j
      cases i <;> simp [entry,selfadjoint]
    · rw [if_neg h,if_neg (Ne.symm h),star_zero]
  · apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rw [ContinuousLinearMap.mul_apply,apply_proj,apply_proj,← ContinuousLinearMap.mul_apply]
    cases i <;> simp [entry,idempotent]

theorem size (n : ℕ) (h : Fintype.card D = 2^n) :
    tr (proj D) = 1 + 6 * ((2 : ℝ)^n)⁻¹ := by
  have ht : (groupVectorFunctional (avg D)).re = ((2 : ℝ)^n)⁻¹ := by
    rw [FixedAverage.trace,h]
    push_cast
    exact congrArg Complex.re (show ((2 : ℂ)^n)⁻¹ = ↑(((2 : ℝ)^n)⁻¹) by push_cast; rfl)
  simp [tr,blocks,Fintype.sum_option,entry,groupVectorFunctional_one,ht]

variable (A : Subgroup G) [Fintype A] (x : Fin 6 → G)

def coords (c : G → GroupHilbert G) : W :=
  WithLp.toLp 2 (fun i => Option.elim i (primitive A c) (fun j => residual A c (x j)))

theorem supported (hDA : D ≤ A) (h : ∀ d : D, ∀ i, Commute (d : G) (x i))
    {c : G → GroupHilbert G} (hc : IsRegularCocycle c) :
    proj D (coords A x c) = coords A x c := by
  apply PiLp.ext
  intro i
  cases i with
  | none => rfl
  | some i =>
    exact (FixedAverage.fixed D (residual A c (x i))).mpr
      fun d => StageCocycle.fixed A hc (hDA d.property) (h d i)

theorem separate {c b : G → GroupHilbert G} (hc : IsRegularCocycle c)
    (hb : IsRegularCocycle b) (he : coords A x c = coords A x b) :
    Set.EqOn c b (Subgroup.closure ((A : Set G) ∪ Set.range x) : Set G) :=
  determine A hc hb (congrArg (fun v : W => v none) he) x
    (fun i => congrArg (fun v : W => v (some i)) he)

end
end Microstates.StageCoordinates
