import CStarAbsorption.PolynomialRepresentatives

/-! # Common analytic radius with finitely many moving generators -/
namespace CStarAbsorption

theorem finite_replacement_bounds {I : Type*} (Q : I → List (ℂ × List I))
    (s : Set I) (hs : s.Finite) (hzero : ∀ i ∉ s, Q i = []) (R : ℝ) (hR : 1 ≤ R) :
    ∃ K : ℝ, ∃ e : ℕ, 1 ≤ K ∧ 1 ≤ e ∧
      (∀ i, polynomialPresentationWeight (Q i) R ≤ K * R) ∧
      (∀ i t, t ∈ Q i → t.2.length ≤ e + 1) := by
  obtain ⟨K₀, hK₀⟩ := (hs.image (fun i => polynomialPresentationWeight (Q i) R)).bddAbove
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  choose d hd using (fun i => polynomialPresentation_degree_bound (Q i))
  obtain ⟨e₀, he₀⟩ := (hs.image d).bddAbove
  refine ⟨K, max 1 e₀, hK, le_max_left _ _, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · exact ((hK₀ (Set.mem_image_of_mem _ hi)).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (le_trans zero_le_one hK) hR)
    · rw [hzero i hi]
      simpa [polynomialPresentationWeight] using mul_nonneg (le_trans zero_le_one hK)
        (le_trans zero_le_one hR)
  · intro i t ht
    by_cases hi : i ∈ s
    · exact (hd i t ht).trans ((he₀ (Set.mem_image_of_mem _ hi)).trans
        ((le_max_right _ _).trans (Nat.le_succ _)))
    · simp [hzero i hi] at ht

theorem bounded_generators_finite_derivative_support_normSeries {I B : Type*}
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (x : I → B) (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (R : ℝ) (hR : 1 ≤ R) (hnorm : ∀ i, ‖x i‖ ≤ R)
    (D : B →ₗ[ℂ] B) (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (s : Set I) (hs : s.Finite) (hzero : ∀ i ∉ s, D (x i) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  classical
  obtain ⟨P, hP⟩ := polynomial_generator_representatives x hx D
  let Q : I → List (ℂ × List I) := fun i => if i ∈ s then P i else []
  have hEval (i : I) : formalPolynomialValue x (Q i) = D (x i) := by
    by_cases hi : i ∈ s
    · simpa only [Q, if_pos hi] using hP i
    · simp [Q, hi, hzero i hi, formalPolynomialValue]
  obtain ⟨K, e, hK, he, hweight, hdeg⟩ := finite_replacement_bounds Q s hs
    (fun i hi => if_neg hi) R hR
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hepos : 0 < (e : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one he)
  have hKe : 0 < K * (e : ℝ) := mul_pos hKpos hepos
  refine ⟨1 / (K * e), one_div_pos.mpr hKe, ?_⟩
  intro a z hz
  obtain ⟨p, rfl⟩ := formalPolynomialValue_surjective x hx a
  obtain ⟨L, hp⟩ := polynomialPresentation_degree_bound p
  apply polynomialDerivation_normSeries_summable x D hD Q hEval p R K L e
    (le_trans zero_le_one hR) hKpos.le hnorm hweight hdeg hp z
  have h := (lt_div_iff₀ hKe).mp hz
  simpa only [mul_assoc] using h

end CStarAbsorption
