import Microstates.ChaosParseval

/-! Dyadic cancellation for centered diagonal terms modulo a linear subspace. -/
namespace Microstates.ChaosBisection
open Filter Topology
noncomputable section
variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : A →ₗ[ℂ] H) (W : ℝ → StarSubalgebra ℂ A) (hm : Monotone W)
    (D : Submodule ℂ A) (R : ℝ → ℝ → A) (C a b : ℝ)
    (hR : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      R u v ∈ W v ∧ (∀ z ∈ W u, inner ℂ (J z) (J (R u v)) = 0) ∧
        ‖J (R u v)‖ ^ 2 ≤ C * (v-u)^2)
    (hc : ∀ u v w, a ≤ u → u ≤ v → v ≤ w → w ≤ b →
      R u w - (R u v + R v w) ∈ D)

include hm hR hc

theorem approx (n : ℕ) {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    ∃ e ∈ W v, (∀ z ∈ W u, inner ℂ (J z) (J e) = 0) ∧
      R u v - e ∈ D ∧ ‖J e‖^2 ≤ C * (v-u)^2 * (1/2:ℝ)^n := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨h1,h2,h3⟩ := hR u v hu huv hv
    exact ⟨_,h1,h2,by simp,by simpa using h3⟩
  | succ n ih =>
    let m := (u+v)/2
    have h : u ≤ m := by unfold m; linarith
    have k : m ≤ v := by unfold m; linarith
    obtain ⟨x,hx,hox,hdx,hbx⟩ := ih hu h (k.trans hv)
    obtain ⟨y,hy,hoy,hdy,hby⟩ := ih (hu.trans h) k hv
    refine ⟨x+y,add_mem (hm k hx) hy,?_,?_,?_⟩
    · intro z hz
      rw [map_add, inner_add_right, hox z hz, hoy z (hm h hz), add_zero]
    · have e := add_mem (hc u m v hu h k hv) (add_mem hdx hdy)
      convert e using 1
      abel
    · rw [map_add, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hoy x hx),
        ← sq, ← sq]
      refine (add_le_add hbx hby).trans_eq ?_
      unfold m
      ring

theorem limit (hab : a ≤ b) : J (R a b) ∈ (D.map J).topologicalClosure := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (C * (b-a)^2)
  rw [mul_zero] at hl
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  obtain ⟨e,_,_,hd,he⟩ := approx J W hm D R C a b hR hc n le_rfl hab le_rfl
  refine ⟨J (R a b - e), ⟨_,hd,rfl⟩, ?_⟩
  rw [dist_eq_norm, map_sub, sub_sub_cancel]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (he.trans_lt hn)

end
end Microstates.ChaosBisection
