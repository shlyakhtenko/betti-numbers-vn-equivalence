import CStarAbsorption.ConcreteAnalyticRadius

/-! # Summing the derivation series in a complete ambient space -/
namespace CStarAbsorption
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

noncomputable def ambientDerivationSeries (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (z : ℂ) (a : A) : B :=
  ∑' j : ℕ, (z ^ j / (j.factorial : ℂ)) • ι ((D ^ j) a)

theorem ambientDerivationSeries_summable (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (z : ℂ) (a : A)
    (h : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖)) :
    Summable (fun j : ℕ => (z ^ j / (j.factorial : ℂ)) • ι ((D ^ j) a)) := by
  apply Summable.of_norm
  simpa only [norm_smul, LinearIsometry.norm_map, Module.End.pow_apply] using h

theorem ambientDerivationSeries_hasSum (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (z : ℂ) (a : A)
    (h : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖)) :
    HasSum (fun j : ℕ => (z ^ j / (j.factorial : ℂ)) • ι ((D ^ j) a))
      (ambientDerivationSeries D ι z a) :=
  (ambientDerivationSeries_summable D ι z a h).hasSum

theorem ambientDerivationSeries_add (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (z : ℂ) (a b : A)
    (ha : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖))
    (hb : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] b‖)) :
    ambientDerivationSeries D ι z (a + b) =
      ambientDerivationSeries D ι z a + ambientDerivationSeries D ι z b := by
  simp only [ambientDerivationSeries, map_add, smul_add]
  exact (ambientDerivationSeries_summable D ι z a ha).tsum_add
    (ambientDerivationSeries_summable D ι z b hb)

omit [CompleteSpace B] in
theorem ambientDerivationSeries_smul (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (z c : ℂ) (a : A) :
    ambientDerivationSeries D ι z (c • a) = c • ambientDerivationSeries D ι z a := by
  simp only [ambientDerivationSeries, map_smul, smul_comm (z ^ _ / _) c]
  exact tsum_const_smul'' c

omit [CompleteSpace B] in
theorem ambientDerivationSeries_at_zero (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B) (a : A) :
    ambientDerivationSeries D ι 0 a = ι a := by
  unfold ambientDerivationSeries
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

noncomputable def ambientDerivationSeriesLinear (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (z : ℂ) (h : ∀ a, Summable
      (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖)) : A →ₗ[ℂ] B where
  toFun := ambientDerivationSeries D ι z
  map_add' a b := ambientDerivationSeries_add D ι z a b (h a) (h b)
  map_smul' c a := ambientDerivationSeries_smul D ι z c a

theorem ambientDerivationSeries_trace (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (φ : B →L[ℂ] ℂ) (hφ : ∀ a, φ (ι (D a)) = 0) (z : ℂ) (a : A)
    (h : Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : A → A)^[j] a‖)) :
    φ (ambientDerivationSeries D ι z a) = φ (ι a) := by
  rw [ambientDerivationSeries, φ.map_tsum (ambientDerivationSeries_summable D ι z a h)]
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [map_smul, Module.End.pow_apply, Function.iterate_succ_apply', hφ, smul_zero]

variable [StarAddMonoid A]
  [StarAddMonoid B] [StarModule ℂ B] [ContinuousStar B]

omit [CompleteSpace B] in
theorem ambientDerivationSeries_star (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (hD : ∀ a, D (star a) = star (D a)) (hι : ∀ a, ι (star a) = star (ι a))
    (z : ℂ) (a : A) :
    ambientDerivationSeries D ι (star z) (star a) = star (ambientDerivationSeries D ι z a) := by
  have hp (j : ℕ) : (D ^ j) (star a) = star ((D ^ j) a) := by
    simp only [Module.End.pow_apply]
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hD]
  unfold ambientDerivationSeries
  rw [tsum_star]
  apply tsum_congr
  intro j
  rw [hp, hι]
  simp only [star_smul, star_div₀, star_pow, star_natCast]

omit [CompleteSpace B] in
theorem ambientDerivationSeries_real_star (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (hD : ∀ a, D (star a) = star (D a)) (hι : ∀ a, ι (star a) = star (ι a))
    (t : ℝ) (a : A) :
    ambientDerivationSeries D ι (t : ℂ) (star a) = star (ambientDerivationSeries D ι (t : ℂ) a) := by
  simpa using ambientDerivationSeries_star D ι hD hι (t : ℂ) a

end CStarAbsorption
