import Microstates.CartesianTuple

namespace Microstates.CartesianError
open VelocityPair CartesianTuple
variable {A H : Type} [CStarAlgebra A] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {m : ℕ} (J : A →ₗ[ℂ] H) (x y : Fin m → A) (z w : Fin m → H)

theorem bound (ε : ℝ) {r : ℝ}
    (h : ∀ i, ‖J (y i) - J (x i) - (ε : ℂ) • z i‖ ≤ r)
    (k : ∀ i, ‖J (star (y i)) - J (star (x i)) - (ε : ℂ) • w i‖ ≤ r)
    (j : Fin (m+m)) :
    ‖J (tuple y j) - J (tuple x j) - (ε : ℂ) • parts z w j‖ ≤ r := by
  cases j using Fin.addCases with
  | left i =>
    simp only [tuple,parts,Fin.append_left,map_smul,map_add]
    refine le_trans (le_of_eq (congrArg norm (show _ = (1/2 : ℂ) •
      ((J (y i) - J (x i) - (ε : ℂ) • z i) +
       (J (star (y i)) - J (star (x i)) - (ε : ℂ) • w i)) from ?_))) ?_
    · module
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    linarith [(norm_add_le _ _).trans (add_le_add (h i) (k i))]
  | right i =>
    simp only [tuple,parts,Fin.append_right,map_smul,map_sub]
    refine le_trans (le_of_eq (congrArg norm (show _ = (-Complex.I/2 : ℂ) •
      ((J (y i) - J (x i) - (ε : ℂ) • z i) -
       (J (star (y i)) - J (star (x i)) - (ε : ℂ) • w i)) from ?_))) ?_
    · module
    rw [norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    linarith [(norm_sub_le _ _).trans (add_le_add (h i) (k i))]

end Microstates.CartesianError
