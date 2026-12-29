import Microstates.RowApproximation

/-! The self-adjoint first variation and the tensor-polynomial remainder. -/
namespace Microstates.QuadraticVariation
open scoped ComplexOrder
open TracialAction RowApproximation Filter Topology PolynomialAction RowTest RealPolynomial
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem quotient_bound {x y v : H} {C ε : ℝ} (he : 0 < ε)
    (h : ‖y - x - ε • v‖ ≤ C * ε^2) :
    dist (ε⁻¹ • (y - x)) v ≤ C * ε := by
  rw [dist_eq_norm, show ε⁻¹ • (y-x) - v = ε⁻¹ • (y-x-ε • v) by
    rw [smul_sub _ (y-x), inv_smul_smul₀ he.ne'], norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he), inv_mul_le_iff₀ he]
  linarith

theorem replace {x y v w : H} {C ε : ℝ} (he : 0 < ε)
    (h : ‖y - x - ε • v‖ ≤ C * ε^2) (hw : dist w v < ε) :
    ‖y - x - ε • w‖ < (C+1) * ε^2 := by
  rw [show y - x - ε • w = y - x - ε • v + ε • (v-w) by rw [smul_sub]; abel]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, ← dist_eq_norm v w, dist_comm v]
  linarith [mul_lt_mul_of_pos_left hw he]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {n m : ℕ} {X : Fin n → A} {Y : ℝ → Fin n → A}
    {V : Fin n → φ.GNS} {C : ℝ}

def quadratic (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (Y : ℝ → Fin n → A)
    (V : Fin n → φ.GNS) (C : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, IsSelfAdjoint (Y ε i) ∧
    ‖embed φ (Y ε i) - embed φ (X i) - ε • V i‖ ≤ C * ε^2

theorem core (hx : ∀ i, IsSelfAdjoint (X i)) (h : quadratic φ X Y V C) (i : Fin n) :
    V i ∈ realCore φ := by
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).const_mul C
  obtain ⟨ε,hy,he,hd⟩ := (h.and (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨_,⟨(ε⁻¹ : ℝ) • (Y ε i - X i), ?_, rfl⟩, ?_⟩
  · change IsSelfAdjoint (ε⁻¹ • (Y ε i - X i))
    rw [IsSelfAdjoint, star_smul, star_trivial, ((hy i).1.sub (hx i)).star_eq]
  · rw [dist_comm, show embed φ (ε⁻¹ • (Y ε i - X i)) = ε⁻¹ • embed φ (Y ε i - X i) from
      ((embed φ).restrictScalars ℝ).map_smul _ _, map_sub]
    exact (quotient_bound he (hy i).2).trans_lt hd

variable (htr : ∀ a b, φ (a*b) = φ (b*a))

theorem approximants (hx : ∀ i, IsSelfAdjoint (X i)) (h : quadratic φ X Y V C)
    (S : Fin m → A) (hs : ∀ i, IsSelfAdjoint (S i))
    (hv : ∀ i, V i ∈ RowOrbit.bimodule φ htr X (embed φ ∘ S)) :
    ∃ (P : ℝ → List (Term n m n)) (Q : ℝ → GaussianPacking.Family n m),
      (∀ ε, real (P ε)) ∧ (∀ ε, represents (P ε) (Q ε)) ∧
      Tendsto (fun ε => eval φ X S (P ε)) (𝓝[>] (0 : ℝ)) (𝓝 V) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
        ‖embed φ (Y ε i) - embed φ (X i) - ε • eval φ X S (P ε) i‖ < (C+1)*ε^2 := by
  obtain ⟨P,Q,hp,hq,hd,ht⟩ := family φ htr X S hx hs V hv (core hx h)
  refine ⟨P,Q,hp,hq,ht,?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with ε hε he
  intro i
  exact replace he (hε i).2 ((dist_le_pi_dist _ _ i).trans_lt (hd ε he))

end
end Microstates.QuadraticVariation
