import Microstates.WickCuts

namespace Microstates.WickFree
open CutJet CutCovariance WickChain WickWords WickCuts HigherWick
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ} {B : Set A} {s : ℕ → A}
    {i j : Option ℕ} {l N n : ℕ} {x y : A}

theorem leading (u : τ 1 = 1) (one : 1 ∈ B) (law : Law τ B s (scalar τ))
    (h : Vanish τ B s N) (w : Word τ B s i j l x) (ne : i ≠ some n)
    (r : ℕ) (lt : r+l ≤ N) (hy : y ∈ B) :
    τ (wick (s n) (r+1) * (x*y)) = 0 := by
  obtain ⟨d,hd,e⟩ := start one h w ne r lt
  rw [higher u one law n r (.mul hd (.base hy)), prod, e]
  simp

theorem vanishes (u : τ 1 = 1) (one : 1 ∈ B) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (law : Law τ B s (scalar τ)) (w : Word τ B s i j l x) : τ x = 0 := by
  induction l using Nat.strong_induction_on generalizing i j x with
  | h l ih =>
    have h : Vanish τ B s l := fun _ _ m _ v lt => ih m lt v
    cases w with
    | single a =>
      cases a with
      | base _ z => exact z
      | noise n k => exact standard u one law n k
    | @cons i j k a b x y f ne tail =>
      cases f with
      | noise n r =>
        simpa using leading u one law h tail ne.symm r (by omega) one
      | base hx _ =>
        rw [tr]
        cases tail with
        | single g =>
          cases g with
          | base _ _ => exact (ne rfl).elim
          | noise n r =>
            rw [higher u one law n r (.base hx)]
            rfl
        | cons g nextNe rest =>
          cases g with
          | base _ _ => exact (ne rfl).elim
          | noise n r =>
            rw [mul_assoc]
            exact leading u one law h rest nextNe.symm r (by omega) hx

end
end Microstates.WickFree
