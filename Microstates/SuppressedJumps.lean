import Microstates.JumpRates

/-! Deleting identities intertwines the two jump generators on bounded tests. -/
namespace Microstates.SuppressedJumps
open Complementation FreeComplements CocycleRates JumpRates
noncomputable section
variable {G J : Type*} [Group G] [Fintype J] (c : J → G → GroupHilbert G)

def marked (f : List G → ℝ) (w : List G) (h : G) :=
  ∑ i : Fin w.length, rate c w i h * (f (split w i h) - f w)

theorem cons (f : List G → ℝ) (g : G) (w : List G) (h : G) :
    marked c f (g :: w) h =
      row c g h * (f (h :: (h⁻¹ * g) :: w) - f (g :: w)) +
      marked c (fun v => f (g :: v)) w h := by
  simp [marked, Fin.sum_univ_succ, rate, split]

theorem finite (f : List G → ℝ) (M : ℝ) (hf : ∀ w, |f w| ≤ M) (w : List G) :
    Summable (marked c f w) := by
  induction w generalizing f with
  | nil =>
    rw [show marked c f [] = (fun _ => 0) by funext h; simp [marked]]
    exact summable_zero
  | cons g w ih =>
    simp only [show marked c f (g :: w) = fun h =>
        row c g h * (f (h :: (h⁻¹ * g) :: w) - f (g :: w)) +
        marked c (fun v => f (g :: v)) w h from funext (cons c f g w)]
    refine Summable.add ?_ (ih _ fun v => hf (g :: v))
    refine Summable.of_norm_bounded ((mass c g).summable.mul_right (M + M)) ?_
    intro h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (row_nonneg c g h)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (hf _) (hf _))) (row_nonneg c g h)

variable [DecidableEq G]

def erase : List G → List G
  | [] => []
  | g :: w => if g = 1 then erase w else g :: erase w

def reduced (f : List G → ℝ) : List G → G → ℝ
  | [], _ => 0
  | g :: w, h =>
    (if h = 1 ∨ h = g then 0 else
      row c g h * (f (h :: (h⁻¹ * g) :: w) - f (g :: w))) +
    reduced (fun v => f (g :: v)) w h

theorem project (hc : ∀ j, IsRegularCocycle (c j)) (f : List G → ℝ) (w : List G) (h : G) :
    marked c (f ∘ erase) w h = reduced c f (erase w) h := by
  induction w generalizing f with
  | nil => simp [marked, erase, reduced]
  | cons g w ih =>
    rw [cons]
    by_cases hg : g = 1
    · subst g
      simpa [erase, inert c hc, Function.comp_def] using ih f
    have ht := ih (fun v => f (g :: v))
    have he : (fun v => (f ∘ erase) (g :: v)) = (fun v => f (g :: v)) ∘ erase := by
      ext v
      simp [erase, hg]
    rw [he, ht, erase, if_neg hg, reduced]
    by_cases hh : h = 1
    · subst h
      simp [erase, hg]
    by_cases hh' : h = g
    · subst h
      simp [erase, hg]
    simp [erase, hg, hh, hh', inv_mul_eq_one]

theorem generator (hc : ∀ j, IsRegularCocycle (c j)) (f : List G → ℝ)
    (M : ℝ) (hf : ∀ w, |f w| ≤ M) (w : List G) :
    HasSum (marked c (f ∘ erase) w) (∑' h, reduced c f (erase w) h) := by
  rw [← show marked c (f ∘ erase) w = reduced c f (erase w) from funext (project c hc f w)]
  exact (finite c _ M (fun v => hf (erase v)) w).hasSum

end
end Microstates.SuppressedJumps
