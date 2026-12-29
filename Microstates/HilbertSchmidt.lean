import Microstates.GramAction

/-! Dimension-independent bounds on the complex extensions of polynomial maps. -/
namespace Microstates.HilbertSchmidt
open MatrixTuple ComplexTrace PolynomialAction MicrostateProfile
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {m n l N : ℕ}

def flatten (u : Full m N) : EuclideanSpace ℂ (Index m N) :=
  WithLp.toLp 2 fun p => u p.1 p.2.2 p.2.1

def hs (u : Full m N) := ‖flatten u‖ / Real.sqrt N

theorem hs_nonneg (u : Full m N) : 0 ≤ hs u := by unfold hs; positivity

theorem hs_add (u v : Full m N) : hs (u + v) ≤ hs u + hs v := by
  unfold hs
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (flatten u) (flatten v)) (by positivity)

def energy (A : Mat N) := ∑ j, ∑ k, ‖A k j‖ ^ 2

theorem energy_nonneg (A : Mat N) : 0 ≤ energy A := by unfold energy; positivity

theorem hs_sq (u : Full m N) : hs u ^ 2 = (∑ i, energy (u i)) / N := by
  rw [hs, div_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2,
    Fintype.sum_prod_type]
  simp only [flatten, WithLp.ofLp_toLp, Fintype.sum_prod_type, energy]

theorem hs_incl (u : Space m N) : hs (incl u) = ‖u‖ := by
  apply (sq_eq_sq₀ (hs_nonneg _) (norm_nonneg _)).mp
  rw [hs_sq, norm_sq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := tr_star_mul (matrix u i)
  rw [(hermitian u i).eq, ← sq] at e
  exact e.symm

theorem energy_star (A : Mat N) : energy Aᴴ = energy A := by
  unfold energy
  rw [Finset.sum_comm]
  simp

theorem energy_left (A B : Mat N) : energy (A * B) ≤ ‖A‖^2 * energy B := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 fun k => B k j)) 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h
  exact h

theorem energy_right (A B : Mat N) : energy (A * B) ≤ ‖B‖^2 * energy A := by
  rw [← energy_star, Matrix.conjTranspose_mul]
  simpa only [Matrix.l2_opNorm_conjTranspose, energy_star] using energy_left Bᴴ Aᴴ

theorem energy_smul (z : ℂ) (A : Mat N) : energy (z • A) = ‖z‖^2 * energy A := by
  simp [energy, mul_pow, Finset.mul_sum]

variable {R : ℝ} {x : Fin n → Mat N}

theorem word_bound (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (p : List (Fin n)) :
    ‖word x p‖ ≤ R ^ p.length := by
  induction p with
  | nil =>
    cases N with
    | zero =>
      rw [word_nil, Subsingleton.elim (1 : Mat 0) 0, norm_zero]
      positivity
    | succ N => simp
  | cons i p ih =>
    rw [word_cons, List.length_cons, pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hx i) ih (norm_nonneg _) hR)

def weight (R : ℝ) (p : Term n m l) := ‖p.z‖ * (R ^ p.b.length * R ^ p.a.length)

theorem weight_nonneg (hR : 0 ≤ R) (p : Term n m l) : 0 ≤ weight R p := by
  unfold weight
  positivity

theorem term_bound (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (p : Term n m l) (u : Full m N) :
    hs (p.eval x u) ≤ weight R p * hs u := by
  apply (sq_le_sq₀ (hs_nonneg _) (mul_nonneg (weight_nonneg hR p) (hs_nonneg _))).mp
  rw [mul_pow, hs_sq, hs_sq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_eq_single p.i]
  · rw [Term.apply, if_pos rfl, energy_smul, weight, mul_pow, mul_pow, mul_assoc (‖p.z‖^2),
      mul_assoc ((R ^ p.b.length)^2)]
    refine mul_le_mul_of_nonneg_left ((energy_right _ _).trans ?_) (sq_nonneg _)
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (word_bound hR hx p.b) 2)
      ((energy_left _ _).trans ?_) (energy_nonneg _) (sq_nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (word_bound hR hx p.a) 2)
      (Finset.single_le_sum (f := fun i => energy (u i)) (fun i _ => energy_nonneg _)
        (Finset.mem_univ p.j)) (energy_nonneg _) (sq_nonneg _)
  · intro i _ hi
    simp [Term.apply, hi, energy]
  · simp

def bound (R : ℝ) (P : List (Term n m l)) := (P.map (weight R)).sum

theorem bound_nonneg (hR : 0 ≤ R) (P : List (Term n m l)) : 0 ≤ bound R P := by
  induction P with
  | nil => simp [bound]
  | cons p P ih => exact add_nonneg (weight_nonneg hR p) ih

theorem eval_bound (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (P : List (Term n m l)) (u : Full m N) :
    hs (evaluate P x u) ≤ bound R P * hs u := by
  induction P with
  | nil =>
    have hz : flatten (0 : Full l N) = 0 := rfl
    simp [evaluate, hs, hz, bound]
  | cons p P ih =>
    rw [eval_cons, LinearMap.add_apply]
    change _ ≤ (weight R p + bound R P) * hs u
    rw [add_mul]
    exact (hs_add _ _).trans (add_le_add (term_bound hR hx p u) ih)

theorem op_bound (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (P : List (Term n m l))
    (Q : Space m N →L[ℝ] Space l N)
    (h : ∀ u, evaluate P x (incl u) = incl (Q u)) : ‖Q‖ ≤ bound R P := by
  refine Q.opNorm_le_bound (bound_nonneg hR P) fun u => ?_
  simpa only [h, hs_incl] using eval_bound hR hx P (incl u)

end
end Microstates.HilbertSchmidt
