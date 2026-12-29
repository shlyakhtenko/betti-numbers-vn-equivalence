import Microstates.TreeSlope
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Positivity

namespace Microstates.TreeAverage
open Filter Topology
noncomputable section
variable {V : Type*} (P : (V → ℝ) →ₗ[ℝ] (V → ℝ))

def avg (n : ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, P^i

theorem formula (n : ℕ) (f : V → ℝ) (x : V) :
    avg P n f x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (P^i) f x := by
  simp [avg, LinearMap.sum_apply, Finset.sum_apply]

variable (contract : ∀ (f : V → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ x, |P f x| ≤ C)
    {f : V → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C)
include contract hb

theorem iterate (n : ℕ) (x : V) : |(P^n) f x| ≤ C := by
  induction n generalizing x with
  | zero => simpa using hb x
  | succ n ih =>
    rw [pow_succ']
    exact contract _ C ih x

theorem bounded (n : ℕ) (x : V) : |avg P n f x| ≤ C := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa [formula] using (abs_nonneg _).trans (hb x)
  rw [formula, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => iterate P contract hb i x)

theorem defect (n : ℕ) (x : V) :
    |P (avg P n f) x - avg P n f x| ≤ (n : ℝ)⁻¹ * (2*C) := by
  have e : P (avg P n f) x - avg P n f x = (n : ℝ)⁻¹ * ((P^n) f x - f x) := by
    have h := Finset.sum_range_sub (fun i => (P^i) f x) n
    simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply,
      Finset.sum_sub_distrib] at h
    rw [← h, mul_sub]
    simp [avg, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    ((add_le_add (iterate P contract hb n x) (hb x)).trans (by linarith))) (by positivity)

end
end Microstates.TreeAverage
