import Microstates.TimeChannels

namespace Microstates.TimeIncrements
open TimeVectors FieldSeries TimeChannels
open scoped InnerProductSpace
noncomputable section
variable {m : ℕ}

def line (j : Fin m) := (channels m).choose j

theorem endpoint (j : Fin m) : line j (seg 0 1) = unit j.val :=
  (channels m).choose_spec.1 j

theorem different {j k : Fin m} (h : j ≠ k) (x y : Time) :
    ⟪line j x,line k y⟫_ℝ = 0 := (channels m).choose_spec.2 j k h x y

def normalized (j : Fin m) (a b : ℝ) :=
  (Real.sqrt (b-a))⁻¹ • line j (seg a b)

theorem length (j : Fin m) {a b : ℝ} (h : a ≤ b) :
    ‖line j (seg a b)‖ = Real.sqrt (b-a) := by
  rw [line,LinearIsometry.norm_map,← TimeVectors.square h,Real.sqrt_sq (norm_nonneg _)]

theorem norm (j : Fin m) {a b : ℝ} (h : a < b) : ‖normalized j a b‖ = 1 := by
  have hp := Real.sqrt_pos.mpr (sub_pos.mpr h)
  rw [normalized,norm_smul,length j h.le, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

theorem disjoint {j k : Fin m} {a b c d : ℝ} (h : j ≠ k ∨ b ≤ c ∨ d ≤ a) :
    ⟪normalized j a b,normalized k c d⟫_ℝ = 0 := by
  rw [normalized,normalized,real_inner_smul_left,real_inner_smul_right]
  suffices ⟪line j (seg a b),line k (seg c d)⟫_ℝ = 0 by rw [this,mul_zero,mul_zero]
  by_cases e : j = k
  · subst k
    rw [line,LinearIsometry.inner_map_map, pairing,max_eq_right]
    rcases h with ne|h|h
    · contradiction
    · exact sub_nonpos.mpr ((min_le_left _ _).trans (h.trans (le_max_right _ _)))
    · exact sub_nonpos.mpr ((min_le_right _ _).trans (h.trans (le_max_left _ _)))
  exact different e _ _

theorem orthonormal {I : Type} (j : I → Fin m) (a b : I → ℝ) (h : ∀ i, a i < b i)
    (hd : ∀ i k, i ≠ k → j i ≠ j k ∨ b i ≤ a k ∨ b k ≤ a i) :
    Orthonormal ℝ (fun i => normalized (j i) (a i) (b i)) :=
  ⟨fun i => norm _ (h i),fun i k ne => disjoint (hd i k ne)⟩

end
end Microstates.TimeIncrements
