import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Strong limits of powers of positive contractions

For a decreasing sequence of positive contractions, convergence of the quadratic
forms controls the norm differences on each vector. Applied to powers, the limit
is the projection onto the fixed space. In particular the intersection projection
is obtained from the powers of a compression, even without any commutativity.
-/

namespace Microstates.PowerLimit

open ContinuousLinearMap Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

omit [CompleteSpace H] in
theorem form_mono {A B : Op} (h : A ≤ B) (x : H) :
    RCLike.re (inner ℂ x (A x)) ≤ RCLike.re (inner ℂ x (B x)) := by
  have hh := ((ContinuousLinearMap.le_def _ _).mp h).re_inner_nonneg_right x
  rwa [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hh

theorem norm_sq_le_form {A : Op} (hA : 0 ≤ A) (hle : A ≤ 1) (x : H) :
    ‖A x‖ ^ 2 ≤ RCLike.re (inner ℂ x (A x)) := by
  have hs : A ^ 2 ≤ A := by
    simpa only [pow_one] using CStarAlgebra.pow_antitone hA hle (show 1 ≤ (2 : ℕ) by decide)
  have he : A ^ 2 = star A * A := by rw [hA.star_eq, sq]
  rw [he] at hs
  have h := form_mono hs x
  rwa [mul_apply, star_eq_adjoint, adjoint_inner_right, inner_self_eq_norm_sq] at h

/-- Variation of the scalar form bounds squared strong variation. -/
theorem dist_sq_le {A B : Op} (hB : 0 ≤ B) (hle : B ≤ A) (hA : A ≤ 1) (x : H) :
    dist (A x) (B x) ^ 2 ≤
      RCLike.re (inner ℂ x (A x)) - RCLike.re (inner ℂ x (B x)) := by
  have h := norm_sq_le_form (sub_nonneg.mpr hle) ((sub_le_self A hB).trans hA) x
  rwa [sub_apply, inner_sub_right, map_sub, ← dist_eq_norm] at h

theorem cauchy_antitone (A : ℕ → Op) (hA : Antitone A) (h₀ : ∀ n, 0 ≤ A n)
    (h₁ : A 0 ≤ 1) (x : H) : CauchySeq fun n => A n x := by
  let f (n : ℕ) := RCLike.re (inner ℂ x (A n x))
  have ha : Antitone f := fun _ _ h => form_mono (hA h) x
  have hb : BddBelow (Set.range f) :=
    ⟨0, Set.forall_mem_range.mpr fun n =>
      ((nonneg_iff_isPositive _).mp (h₀ n)).re_inner_nonneg_right x⟩
  have hs := (tendsto_atTop_ciInf ha hb).cauchySeq
  rw [Metric.cauchySeq_iff] at hs ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε ^ 2) (pow_pos hε 2)
  have step (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) (hmn : m ≤ n) :
      dist (A m x) (A n x) < ε := by
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    have h := hN m hm n hn
    rw [Real.dist_eq] at h
    exact (dist_sq_le (h₀ n) (hA hmn) ((hA (Nat.zero_le m)).trans h₁) x).trans_lt
      ((le_abs_self _).trans_lt h)
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_total m n with h | h
  · exact step m n hm hn h
  · rw [dist_comm]
    exact step n m hn hm h

/-- It suffices to identify the fixed space elementwise. -/
theorem tendsto_of_fixed {T : Op} (h₀ : 0 ≤ T) (h₁ : T ≤ 1)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : ∀ y, y ∈ K ↔ T y = y) (x : H) :
    Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 (K.starProjection x)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchy_antitone (fun n => T ^ n) (CStarAlgebra.pow_antitone h₀ h₁)
      (CStarAlgebra.pow_nonneg h₀) (by simp) x)
  have hfix : T y = y := by
    apply tendsto_nhds_unique_of_eventuallyEq (T.continuous.continuousAt.tendsto.comp hy)
      (hy.comp (tendsto_add_atTop_nat 1))
    exact Eventually.of_forall fun n => by simp only [Function.comp_apply, pow_succ', mul_apply]
  have he : K.starProjection x = y := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hK y).mpr hfix)
    intro z hz
    have hz' : ∀ n : ℕ, (T ^ n) z = z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply, ih, (hK z).mp hz]
    rw [inner_sub_left, sub_eq_zero]
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := z)))
    refine Eventually.of_forall fun n => ?_
    change inner ℂ x z = inner ℂ ((T ^ n) x) z
    have h : adjoint (T ^ n) = T ^ n := by
      rw [← star_eq_adjoint, (h₀.isSelfAdjoint.pow n).star_eq]
    simpa only [h, hz'] using (adjoint_inner_left (T ^ n) z x).symm
  rwa [he]

/-- Strong convergence to the orthogonal projection onto ker (1 − T). -/
theorem tendsto_pow {T : Op} (h₀ : 0 ≤ T) (h₁ : T ≤ 1) (x : H) :
    Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 ((1 - T).ker.starProjection x)) := by
  apply tendsto_of_fixed h₀ h₁
  intro y
  change (1 - T) y = 0 ↔ T y = y
  rw [sub_apply, one_apply, sub_eq_zero, eq_comm]

section Intersection

variable {P Q : H →L[ℂ] H}

theorem compression_bounds (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    0 ≤ P * Q * P ∧ P * Q * P ≤ 1 := by
  have h₀ := star_left_conjugate_nonneg hQ.nonneg P
  have h₁ := star_left_conjugate_le_conjugate hQ.le_one P
  rw [hP.isSelfAdjoint.star_eq] at h₀ h₁
  rw [mul_one, hP.isIdempotentElem.eq] at h₁
  exact ⟨h₀, h₁.trans hP.le_one⟩

/-- The fixed points of PQP are precisely those fixed by both projections. -/
theorem fixed_compression (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : H) :
    (P * Q * P) x = x ↔ P x = x ∧ Q x = x := by
  constructor
  · intro hx
    have hp : P x = x := by
      calc
        P x = P ((P * Q * P) x) := congrArg P hx.symm
        _ = (P * P * Q * P) x := by simp only [mul_apply]
        _ = x := by rw [hP.isIdempotentElem.eq, hx]
    rw [mul_apply, hp, mul_apply] at hx
    refine ⟨hp, eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) ?_ ?_⟩
    · simpa using Q.le_of_opNorm_le hQ.norm_le x
    · have h := adjoint_inner_right P (Q x) x
      rw [← star_eq_adjoint, hP.isSelfAdjoint.star_eq, hp, hx] at h
      rw [h, inner_self_eq_norm_sq]
  · rintro ⟨hp, hq⟩
    rw [mul_apply, hp, mul_apply, hq, hp]

theorem tendsto_compression (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (hK : ∀ y, y ∈ K ↔ P y = y ∧ Q y = y) (x : H) :
    Tendsto (fun n : ℕ => ((P * Q * P) ^ n) x) atTop (𝓝 (K.starProjection x)) := by
  obtain ⟨h₀, h₁⟩ := compression_bounds hP hQ
  exact tendsto_of_fixed h₀ h₁ K (fun y => (hK y).trans (fixed_compression hP hQ y).symm) x

/-- Strong approximation of the projection onto the intersection of closed subspaces. -/
theorem tendsto_inf (U V : Submodule ℂ H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [(U ⊓ V).HasOrthogonalProjection]
    (x : H) :
    Tendsto (fun n : ℕ => ((U.starProjection * V.starProjection * U.starProjection) ^ n) x)
      atTop (𝓝 ((U ⊓ V).starProjection x)) := by
  apply tendsto_compression isStarProjection_starProjection isStarProjection_starProjection
  intro y
  simp only [Submodule.mem_inf, Submodule.starProjection_eq_self_iff]

end Intersection

end Microstates.PowerLimit
