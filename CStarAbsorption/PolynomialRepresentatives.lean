import CStarAbsorption.PolynomialMajorantSeries

/-! # Polynomial representatives from algebraic generation -/
namespace CStarAbsorption
variable {I A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def formalPolynomialMultiply (p q : List (ℂ × List I)) : List (ℂ × List I) :=
  p.flatMap (fun t => (q.map (fun u => (u.1, t.2 ++ u.2 ++ []))).map
    (fun u => (t.1 * u.1, u.2)))

theorem formalPolynomialMultiply_value (x : I → A) (p q : List (ℂ × List I)) :
    formalPolynomialValue x (formalPolynomialMultiply p q) =
      formalPolynomialValue x p * formalPolynomialValue x q := by
  simp only [formalPolynomialMultiply, formalPolynomialValue_flatMap,
    formalPolynomialValue_scale, formalPolynomialValue_context, List.map_nil, List.prod_nil,
    mul_one, ← smul_mul_assoc]
  exact List.sum_map_mul_right p (fun t => t.1 • (t.2.map x).prod) _

noncomputable def polynomialValueSubalgebra (x : I → A) : Subalgebra ℂ A where
  carrier := Set.range (formalPolynomialValue x)
  algebraMap_mem' c := ⟨[(c, [])], by simp [formalPolynomialValue, Algebra.smul_def]⟩
  zero_mem' := ⟨[], by simp [formalPolynomialValue]⟩
  one_mem' := ⟨[(1, [])], by simp [formalPolynomialValue]⟩
  add_mem' := by
    rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p ++ q, formalPolynomialValue_append x p q⟩
  mul_mem' := by
    rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨formalPolynomialMultiply p q, formalPolynomialMultiply_value x p q⟩

theorem formalPolynomialValue_surjective (x : I → A)
    (hx : Algebra.adjoin ℂ (Set.range x) = ⊤) :
    Function.Surjective (formalPolynomialValue x) := by
  have h : Algebra.adjoin ℂ (Set.range x) ≤ polynomialValueSubalgebra x := by
    apply Algebra.adjoin_le
    rintro a ⟨i, rfl⟩
    exact ⟨[(1, [i])], by simp [formalPolynomialValue]⟩
  rw [hx] at h
  intro a
  exact h (show a ∈ (⊤ : Subalgebra ℂ A) from trivial)

theorem polynomial_generator_representatives (x : I → A)
    (hx : Algebra.adjoin ℂ (Set.range x) = ⊤) (D : A →ₗ[ℂ] A) :
    ∃ Q : I → List (ℂ × List I), ∀ i, formalPolynomialValue x (Q i) = D (x i) := by
  exact Classical.axiomOfChoice (fun i => formalPolynomialValue_surjective x hx (D (x i)))

theorem polynomialPresentation_degree_bound (p : List (ℂ × List I)) :
    ∃ L : ℕ, ∀ t ∈ p, t.2.length ≤ L := by
  refine ⟨(p.map (fun t => t.2.length)).sum, ?_⟩
  intro t ht
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) t.2.length
    (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem polynomial_uniform_generator_bounds {I B : Type*} [Finite I]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (x : I → B) (Q : I → List (ℂ × List I)) :
    ∃ R K : ℝ, ∃ e : ℕ, 1 ≤ R ∧ 1 ≤ K ∧ 1 ≤ e ∧
      (∀ i, ‖x i‖ ≤ R) ∧
      (∀ i, polynomialPresentationWeight (Q i) R ≤ K * R) ∧
      (∀ i t, t ∈ Q i → t.2.length ≤ e + 1) := by
  obtain ⟨R₀, hR₀⟩ := (Set.finite_range (fun i => ‖x i‖)).bddAbove
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range
    (fun i => polynomialPresentationWeight (Q i) R)).bddAbove
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  choose d hd using (fun i => polynomialPresentation_degree_bound (Q i))
  obtain ⟨e₀, he₀⟩ := (Set.finite_range d).bddAbove
  refine ⟨R, K, max 1 e₀, hR, hK, le_max_left _ _, ?_, ?_, ?_⟩
  · intro i
    exact (hR₀ (Set.mem_range_self i)).trans (le_max_right _ _)
  · intro i
    calc
      polynomialPresentationWeight (Q i) R ≤ K :=
        (hK₀ (Set.mem_range_self i)).trans (le_max_right _ _)
      _ ≤ K * R := le_mul_of_one_le_right (le_trans zero_le_one hK) hR
  · intro i t ht
    exact (hd i t ht).trans ((he₀ (Set.mem_range_self i)).trans
      ((le_max_right _ _).trans (Nat.le_succ _)))

theorem finitely_generated_derivation_normSeries {I B : Type*} [Finite I]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    (x : I → B) (hx : Algebra.adjoin ℂ (Set.range x) = ⊤) (D : B →ₗ[ℂ] B)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : B, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • (D : B → B)^[j] a‖) := by
  obtain ⟨Q, hEval⟩ := polynomial_generator_representatives x hx D
  obtain ⟨R, K, e, hR, hK, he, hnorm, hweight, hdeg⟩ :=
    polynomial_uniform_generator_bounds x Q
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
