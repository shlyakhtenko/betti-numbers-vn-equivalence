import Microstates.CocycleRates

/-! The marked transitions of Remark 3.5. Equal entries have separate clocks. -/
namespace Microstates.JumpRates

open Complementation FreeComplements CocycleRates
noncomputable section
variable {G J : Type*} [Group G] [Fintype J] (c : J → G → GroupHilbert G)

def split : (w : List G) → Fin w.length → G → List G
  | [], i, _ => Fin.elim0 i
  | g :: w, i, h => Fin.cases (h :: (h⁻¹ * g) :: w)
      (fun j => g :: split w j h) i

theorem product (w : List G) (i : Fin w.length) (h : G) :
    (split w i h).prod = w.prod := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons g w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [split, mul_assoc]
    · simp [split, ih]

theorem length (w : List G) (i : Fin w.length) (h : G) :
    (split w i h).length = w.length + 1 := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons g w ih =>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [split, ih]

def rate (w : List G) (i : Fin w.length) (h : G) := row c (w.get i) h

def total (w : List G) := ∑ i : Fin w.length, ‖vec c (w.get i)‖ ^ 2

omit [Group G] in
theorem total_cons (g : G) (w : List G) :
    total c (g :: w) = ‖vec c g‖ ^ 2 + total c w := by
  simp [total, Fin.sum_univ_succ]

omit [Group G] in
theorem total_nonneg (w : List G) : 0 ≤ total c w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Group G] in
theorem clocks (w : List G) :
    HasSum (fun h => ∑ i : Fin w.length, rate c w i h) (total c w) :=
  hasSum_sum fun i _ => mass c (w.get i)

theorem inert (hc : ∀ j, IsRegularCocycle (c j)) (h : G) :
    row c 1 h = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [regularCocycle_one (hc j)]
  change ‖(0 : ℂ)‖ ^ 2 = 0
  simp

omit [Group G] in
theorem total_append (v w : List G) :
    total c (v ++ w) = total c v + total c w := by
  induction v with
  | nil => rw [List.nil_append, show total c [] = 0 by simp [total], zero_add]
  | cons g v ih => rw [List.cons_append, total_cons, ih, total_cons, add_assoc]

end
end Microstates.JumpRates
