import Microstates.RowTest

/-! Approximating the projections of the coordinate rows gives a common threshold. -/
namespace Microstates.RowDimension
open Filter Topology RowTest MatrixTuple MicrostateProfile PolynomialAction HilbertSchmidt
noncomputable section
variable {m n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] (e : Fin m → H)

def dimension := ∑ i, ‖S.starProjection (e i)‖^2

def error (y : Fin m → H) := ∑ i, ‖e i - y i‖^2

theorem error_projection (he : ∀ i, ‖e i‖ = 1) :
    error e (fun i => S.starProjection (e i)) + dimension S e = m := by
  rw [error, dimension, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := S.norm_sq_eq_add_norm_sq_starProjection (e i)
      rw [Submodule.starProjection_orthogonal_val, he i] at h
      linarith
    _ = _ := by simp

theorem choose {d : ℝ} (he : ∀ i, ‖e i‖ = 1) (hd : d < dimension S e)
    {ι : Type*} (rows : ι → Fin m → H)
    (h : (fun i => S.starProjection (e i)) ∈ closure (Set.range rows)) :
    ∃ j : ι, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ error e (rows j) < ((m : ℝ) - d) * c^2 := by
  have hlt : error e (fun i => S.starProjection (e i)) < (m : ℝ) - d := by
    linarith [error_projection S e he]
  have hc : Continuous (error e) := by unfold error; fun_prop
  obtain ⟨_, ⟨j,rfl⟩, hj⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (hc.continuousAt.eventually (gt_mem_nhds hlt))).exists
  have ht : Tendsto (fun c : ℝ => ((m : ℝ) - d) * c^2) (𝓝[<] 1) (𝓝 ((m : ℝ) - d)) := by
    simpa using ((continuous_const.mul (continuous_id.pow 2) :
      Continuous (fun c : ℝ => ((m : ℝ)-d) * c^2)).continuousWithinAt
        (x := 1) (s := Set.Iio 1)).tendsto
  obtain ⟨c,hl,hc',hcost⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).and
    (eventually_mem_nhdsWithin.and (ht.eventually (lt_mem_nhds hj)))).exists
  exact ⟨j,c,hl,hc',hcost⟩

variable {A : Type*} [Semiring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {R d : ℝ}

theorem lower (hτ : τ 1 = 1) (hR : 0 ≤ R)
    (he : ∀ i, ‖e i‖ = 1) (hd : d < dimension S e)
    {ι : Type*} (rows : ι → Fin m → H)
    (h : (fun i => S.starProjection (e i)) ∈ closure (Set.range rows))
    (U : ι → List (Term n n m))
    (hU : ∀ j, ∃ W, represents (U j) W)
    (P : ℝ → List (Term n m n)) (Q : ℝ → GaussianPacking.Family n m)
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), represents (P ε) (Q ε))
    (ht : ∀ j, Tendsto (fun ε => cost τ X (U j) (P ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (error e (rows j)))) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GaussianPacking.LowerSubspaces τ X R (Q ε) d l := by
  obtain ⟨j,c,hc,hc',hj⟩ := choose S e he hd rows h
  obtain ⟨W,hW⟩ := hU j
  have hb := bound_nonneg hR (U j)
  refine ⟨(1-c)/(bound R (U j)+1), div_pos (sub_pos.mpr hc') (by positivity), ?_⟩
  filter_upwards [hP, (ht j).eventually (gt_mem_nhds hj)] with ε hq hε
  exact transfer hτ hR hc hW hq hε

end
end Microstates.RowDimension
