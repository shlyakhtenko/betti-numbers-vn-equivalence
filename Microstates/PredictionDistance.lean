import Microstates.ScoreRegularity

namespace Microstates.PredictionDistance
open JacobianScore JacobianProjection JacobianSecant JacobianExpectation TracialAction
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n : ℕ} (X S : Fin n → A)

include ht in
theorem approximate (B : StarSubalgebra ℂ A) {x : A} (hx : IsSelfAdjoint x)
    {b : ℝ} (hb : ‖embed φ x - (space φ B).starProjection (embed φ x)‖^2 < b) :
    ∃ y ∈ B, IsSelfAdjoint y ∧ ‖embed φ (x-y)‖^2 < b := by
  have ex : ∃ y ∈ B, ‖embed φ x - embed φ y‖^2 < b := by
    by_contra! h
    have sub : (space φ B : Set φ.GNS) ⊆ {w | b ≤ ‖embed φ x - w‖^2} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      rintro _ ⟨y,hy,rfl⟩
      exact h y hy
    exact hb.not_ge (sub ((space φ B).starProjection_apply_mem _))
  obtain ⟨y,hy,he⟩ := ex
  let z := (1/2:ℂ) • (y + star y)
  have hs : IsSelfAdjoint z := by simp [IsSelfAdjoint,z,star_smul,add_comm]
  refine ⟨z,SMulMemClass.smul_mem _ (add_mem hy (star_mem hy)),hs,?_⟩
  have hh : ‖embed φ (star (x-y))‖ = ‖embed φ (x-y)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [TracialAction.norm_sq,TracialAction.norm_sq,star_star,ht]
  rw [← map_sub] at he
  refine lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) he
  have e : x-z = (1/2:ℂ) • ((x-y) + star (x-y)) := by
    rw [star_sub,hx.star_eq]
    unfold z
    module
  rw [e,map_smul,map_add,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith [norm_add_le (embed φ (x-y)) (embed φ (star (x-y)))]

variable (hs : ∀ i, IsSelfAdjoint (S i)) (hv : ∀ i, φ (S i * S i) = 1)
include hs hv

theorem energy (u : ℝ) :
    ∑ i, ‖embed φ (S i) - (space φ (algebra X S u)).starProjection (embed φ (S i))‖^2 =
      n - score φ X S u := by
  rw [eq_sub_iff_add_eq,score,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
  have h (i : Fin n) := Submodule.norm_sq_eq_add_norm_sq_starProjection (embed φ (S i))
    (space φ (algebra X S u))
  have e (i : Fin n) :
      ‖embed φ (S i) - (space φ (algebra X S u)).starProjection (embed φ (S i))‖^2 +
      ‖project φ (algebra X S u) n (lift φ S) i‖^2 = 1 := by
    have hi := h i
    rw [Submodule.starProjection_orthogonal_val,TracialAction.norm_sq,(hs i).star_eq,hv] at hi
    rw [add_comm]
    exact hi.symm
  simp_rw [e]
  simp

include ht in
theorem choose (u : ℝ) {R : ℝ} (hR : n - score φ X S u < R) :
    ∃ Y : Fin n → A, (∀ i, Y i ∈ algebra X S u) ∧ (∀ i, IsSelfAdjoint (Y i)) ∧
      ∑ i, ‖embed φ (S i - Y i)‖^2 < R := by
  let δ := (R - (n - score φ X S u)) / ((n:ℝ)+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hR) (by positivity)
  let d := fun i => ‖embed φ (S i) -
    (space φ (algebra X S u)).starProjection (embed φ (S i))‖^2
  choose Y hY hsym he using fun i =>
    approximate φ ht (algebra X S u) (hs i) (lt_add_of_pos_right (d i) hd)
  refine ⟨Y,hY,hsym,lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (he i).le) ?_⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hδ : δ * ((n:ℝ)+1) = R - (n - score φ X S u) := div_mul_cancel₀ _ (by positivity)
  have h : ∑ i, d i = n - score φ X S u := energy φ X S hs hv u
  linarith

end
end Microstates.PredictionDistance
