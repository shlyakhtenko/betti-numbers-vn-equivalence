import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Microstates.DeterminantLog
open Matrix Polynomial Real
open scoped ComplexOrder
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem coefficient (t : ι → ℝ) :
    ∃ k : ℕ, (∏ i, (X - C (t i : ℂ))).coeff k =
      ∏ i ∈ Finset.univ.filter (fun i => t i ≠ 0), -(t i : ℂ) := by
  classical
  let z := Finset.univ.filter (fun i => ¬ t i ≠ 0)
  let f := fun i => X - C (t i : ℂ)
  have he : ∏ i ∈ z, f i = X ^ z.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h : t i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    simp [f,h]
  refine ⟨0 + z.card,?_⟩
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => t i ≠ 0) f,he,
    coeff_mul_X_pow,← constantCoeff_apply,map_prod]
  simp [f]

theorem integral_roots (t : ι → ℝ) (p : ℤ[X])
    (hp : p.map (Int.castRingHom ℂ) = ∏ i, (X - C (t i : ℂ))) :
    0 ≤ ∑ i, log (t i) := by
  classical
  obtain ⟨k,hk⟩ := coefficient t
  rw [← hp,coeff_map,Int.coe_castRingHom] at hk
  dsimp only at hk
  let s := Finset.univ.filter (fun i => t i ≠ 0)
  have h (i) (hi : i ∈ s) : t i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hz : p.coeff k ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hk
    exact (Finset.prod_ne_zero_iff.mpr (fun i hi => neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (h i hi)))) hk.symm
  have hl : (1:ℝ) ≤ ‖(p.coeff k : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  rw [hk,norm_prod] at hl
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,← Finset.abs_prod] at hl
  have he := log_nonneg hl
  rw [Real.log_abs,Real.log_prod h] at he
  rw [← Finset.sum_subset (Finset.filter_subset (fun i => t i ≠ 0) Finset.univ)]
  · exact he
  · intro i hi hn
    simp only [Finset.mem_filter,hi,true_and,not_not] at hn
    simp [hn]

theorem entropy [DecidableEq ι] (M : Matrix ι ι ℤ) {A : Matrix ι ι ℂ}
    (ha : A.PosSemidef) (he : M.map (Int.castRingHom ℂ) = A) :
    ∑ i, |log (ha.1.eigenvalues i)| ≤ 2 * A.trace.re := by
  have hp : M.charpoly.map (Int.castRingHom ℂ) = ∏ i, (X - C (ha.1.eigenvalues i : ℂ)) := by
    rw [← Matrix.charpoly_map,he]
    exact ha.1.charpoly_eq
  have hl := integral_roots _ _ hp
  have ht : A.trace.re = ∑ i, ha.1.eigenvalues i := by
    rw [ha.1.trace_eq_sum_eigenvalues,Complex.re_sum]
    simp
  rw [ht]
  have hi (t : ℝ) (h : 0 ≤ t) : |log t| + log t ≤ 2*t := by
    rcases h.eq_or_lt with e|e
    · simp [← e]
    rcases le_total 0 (log t) with h₀|h₀
    · rw [abs_of_nonneg h₀]
      linarith [Real.log_le_sub_one_of_pos e]
    · rw [abs_of_nonpos h₀]
      linarith
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi _ (ha.eigenvalues_nonneg i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith

end
end Microstates.DeterminantLog
