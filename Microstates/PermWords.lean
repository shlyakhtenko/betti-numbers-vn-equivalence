import Microstates.PermParts

namespace Microstates.PermWords
open Filter Equiv MicrostateProfile PermParts PermTrace PermError SoficModels
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1000000
variable {A G : Type} [Group G] [DecidableEq G] [Ring A] [Star A] [Algebra ℂ A]
    {m : ℕ} (φ : A →ₗ[ℂ] ℂ) (u : G →* A) (z : Fin m → G)
    (inv : ∀ g, star (u g) = u g⁻¹) (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)

omit [Group G] [DecidableEq G] in
theorem mem (g : G) : ∀ᶠ s : Finset G in atTop, g ∈ s :=
  (eventually_ge_atTop ({g} : Finset G)).mono fun _ h => h (Finset.mem_singleton_self _)

include inv reg in
theorem estimate (w : List (Fin (m+m))) (g : G) :
    ∀ᶠ s : Finset G in atTop, ∀ (N : ℕ), 0 < N → ∀ (δ : ℝ), 0 ≤ δ →
      ∀ p : G → Perm (Fin N), Good (s : Set G) δ p → ∀ a : Perm (Fin N),
      ‖linear N (word (coords (fun i => P N (p (z i)))) w * P N a) -
        φ (word (coords (fun i => u (z i))) w * u g)‖ ≤
          err a (p g) / N + (w.length + 1 : ℝ) * δ := by
  induction w using List.reverseRecOn generalizing g with
  | nil =>
    filter_upwards [mem g] with s hg N hn δ hd p hp a
    simp only [word_nil, one_mul, linear_apply, reg, List.length_nil, Nat.cast_zero, zero_add]
    exact PermTrace.estimate hp hd hn hg a
  | append_singleton w j ih =>
    filter_upwards [mem g, eventually_all.mpr (fun i => mem (z i)),
      eventually_all.mpr (fun i => mem ((z i)⁻¹*g)),
      eventually_all.mpr (fun i => ih (z i*g)),
      eventually_all.mpr (fun i => ih ((z i)⁻¹*g))] with s hg hz hz' hl hr N hn δ hd p hp a
    rw [PermParts.append, PermParts.append]
    apply PermParts.combine
    intro i
    have step (b : Perm (Fin N)) (x : G)
        (h : err b (p x) ≤ err a (p g) + δ*N) :
        err b (p x) / N + (w.length + 1 : ℝ) * δ ≤
          err a (p g) / N + ((w ++ [j]).length + 1 : ℝ) * δ := by
      have hn' : (0 : ℝ) < N := by exact_mod_cast hn
      have hh := div_le_div_of_nonneg_right h hn'.le
      rw [add_div, mul_div_cancel_right₀ _ hn'.ne'] at hh
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
      linarith
    constructor
    · simp only [test,LinearMap.coe_mk,AddHom.coe_mk, ← map_mul]
      exact (hl i N hn δ hd p hp (p (z i) * a)).trans
        (step _ _ (PermError.left hp (hz i) hg a))
    · simp only [test,LinearMap.coe_mk,AddHom.coe_mk, PermTrace.adjoint, inv, ← map_mul]
      exact (hr i N hn δ hd p hp ((p (z i))⁻¹ * a)).trans
        (step _ _ (PermError.inverse hp (hz i) (hz' i) a))

end
end Microstates.PermWords
