import CStarAbsorption.PolynomialReplacementEvaluation

/-! # Weighted coefficient estimates for formal differentiation -/
namespace CStarAbsorption
variable {I : Type*}

theorem polynomialWeight_append (p q : List (ℂ × List I)) (R : ℝ) :
    polynomialPresentationWeight (p ++ q) R =
      polynomialPresentationWeight p R + polynomialPresentationWeight q R := by
  simp [polynomialPresentationWeight]

theorem polynomialWeight_flatMap {J : Type*} (l : List J)
    (f : J → List (ℂ × List I)) (R : ℝ) :
    polynomialPresentationWeight (l.flatMap f) R =
      (l.map (fun j => polynomialPresentationWeight (f j) R)).sum := by
  induction l with
  | nil => simp [polynomialPresentationWeight]
  | cons j l ih => simp [List.flatMap_cons, polynomialWeight_append, ih]

theorem polynomialWeight_context (u v : List I) (p : List (ℂ × List I)) (R : ℝ) :
    polynomialPresentationWeight (p.map (fun t => (t.1, u ++ t.2 ++ v))) R =
      R ^ u.length * polynomialPresentationWeight p R * R ^ v.length := by
  induction p with
  | nil => simp [polynomialPresentationWeight]
  | cons t p ih =>
    simp only [polynomialPresentationWeight, List.map_cons, List.sum_cons,
      List.length_append, pow_add] at ih ⊢
    rw [ih]
    ring

theorem polynomialWeight_scale (c : ℂ) (p : List (ℂ × List I)) (R : ℝ) :
    polynomialPresentationWeight (p.map (fun t => (c * t.1, t.2))) R =
      ‖c‖ * polynomialPresentationWeight p R := by
  induction p with
  | nil => simp [polynomialPresentationWeight]
  | cons t p ih =>
    simp only [polynomialPresentationWeight, List.map_cons, List.sum_cons, norm_mul] at ih ⊢
    rw [ih]
    ring

theorem wordCuts_length (w : List I) : (wordCuts w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordCuts, ih]

theorem formalWordDerivative_weight (Q : I → List (ℂ × List I)) (w : List I)
    (R K : ℝ) (hR : 0 ≤ R)
    (hQ : ∀ i, polynomialPresentationWeight (Q i) R ≤ K * R) :
    polynomialPresentationWeight (formalWordDerivative Q w) R ≤
      K * w.length * R ^ w.length := by
  simp only [formalWordDerivative, polynomialWeight_flatMap, polynomialWeight_context]
  have hcut (t : List I × I × List I) (ht : t ∈ wordCuts w) :
      R ^ t.1.length * polynomialPresentationWeight (Q t.2.1) R * R ^ t.2.2.length ≤
        K * R ^ w.length := by
    have hw := (mem_wordCuts w t.1 t.2.1 t.2.2).mp ht
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hQ t.2.1) (pow_nonneg hR t.1.length))
      (pow_nonneg hR t.2.2.length)
    calc
      _ ≤ R ^ t.1.length * (K * R) * R ^ t.2.2.length := h
      _ = K * R ^ w.length := by
        rw [hw]
        simp only [List.length_append, List.length_cons, pow_add, pow_succ]
        ring
  have h := List.sum_le_sum hcut
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, wordCuts_length,
    mul_left_comm, mul_assoc] using h

theorem formalPolynomialDerivative_weight (Q : I → List (ℂ × List I))
    (p : List (ℂ × List I)) (R K : ℝ) (L : ℕ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hQ : ∀ i, polynomialPresentationWeight (Q i) R ≤ K * R)
    (hp : ∀ t ∈ p, t.2.length ≤ L) :
    polynomialPresentationWeight (formalPolynomialDerivative Q p) R ≤
      K * L * polynomialPresentationWeight p R := by
  simp only [formalPolynomialDerivative, polynomialWeight_flatMap, polynomialWeight_scale]
  have ht (t : ℂ × List I) (ht : t ∈ p) :
      ‖t.1‖ * polynomialPresentationWeight (formalWordDerivative Q t.2) R ≤
        (K * L) * (‖t.1‖ * R ^ t.2.length) := by
    have hn : (t.2.length : ℝ) ≤ L := by exact_mod_cast hp t ht
    calc
      _ ≤ ‖t.1‖ * (K * t.2.length * R ^ t.2.length) :=
        mul_le_mul_of_nonneg_left (formalWordDerivative_weight Q t.2 R K hR hQ)
          (norm_nonneg _)
      _ ≤ ‖t.1‖ * (K * L * R ^ t.2.length) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK)
            (pow_nonneg hR _)) (norm_nonneg _)
      _ = (K * L) * (‖t.1‖ * R ^ t.2.length) := by ring
  exact (List.sum_le_sum ht).trans_eq (List.sum_map_mul_left _ _ _)

theorem formalPolynomialDerivative_iterate_weight (Q : I → List (ℂ × List I))
    (p : List (ℂ × List I)) (R K : ℝ) (L e : ℕ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hQ : ∀ i, polynomialPresentationWeight (Q i) R ≤ K * R)
    (hdeg : ∀ i t, t ∈ Q i → t.2.length ≤ e + 1)
    (hp : ∀ t ∈ p, t.2.length ≤ L) (j : ℕ) :
    polynomialPresentationWeight ((formalPolynomialDerivative Q)^[j] p) R ≤
      polynomialPresentationWeight p R *
        ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := formalPolynomialDerivative_weight Q ((formalPolynomialDerivative Q)^[j] p)
      R K (L + j * e) hR hK hQ
      (formalPolynomialDerivative_iterate_degree Q p L e hdeg hp j)
    calc
      _ ≤ (K * (L + j * e : ℕ)) *
          polynomialPresentationWeight ((formalPolynomialDerivative Q)^[j] p) R := h
      _ ≤ (K * (L + j * e : ℕ)) * (polynomialPresentationWeight p R *
          ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ))) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg hK (Nat.cast_nonneg _))
      _ = polynomialPresentationWeight p R *
          ∏ i ∈ Finset.range (j + 1), (K * (L + i * e : ℕ)) := by
        rw [Finset.prod_range_succ]
        ring

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]

theorem formalPolynomialValue_norm_le (x : I → A) (p : List (ℂ × List I))
    (R : ℝ) (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    ‖formalPolynomialValue x p‖ ≤ polynomialPresentationWeight p R := by
  induction p with
  | nil => simp [formalPolynomialValue, polynomialPresentationWeight]
  | cons t p ih =>
    have ht : ‖(t.2.map x).prod‖ ≤ R ^ t.2.length := by
      apply (polynomialWord_norm_le (t.2.map x) R hR ?_).trans_eq
        (congrArg (fun n => R ^ n) (List.length_map ..))
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact hx i
    calc
      ‖formalPolynomialValue x (t :: p)‖ ≤
          ‖t.1‖ * ‖(t.2.map x).prod‖ + ‖formalPolynomialValue x p‖ := by
        simpa only [formalPolynomialValue, List.map_cons, List.sum_cons, norm_smul]
          using norm_add_le (t.1 • (t.2.map x).prod) (formalPolynomialValue x p)
      _ ≤ ‖t.1‖ * R ^ t.2.length + polynomialPresentationWeight p R :=
        add_le_add (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) ih
      _ = polynomialPresentationWeight (t :: p) R := rfl

theorem polynomialDerivation_iterate_norm_le (x : I → A) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (Q : I → List (ℂ × List I)) (hEval : ∀ i, formalPolynomialValue x (Q i) = D (x i))
    (p : List (ℂ × List I)) (R K : ℝ) (L e : ℕ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hx : ∀ i, ‖x i‖ ≤ R)
    (hQ : ∀ i, polynomialPresentationWeight (Q i) R ≤ K * R)
    (hdeg : ∀ i t, t ∈ Q i → t.2.length ≤ e + 1)
    (hp : ∀ t ∈ p, t.2.length ≤ L) (j : ℕ) :
    ‖(D : A → A)^[j] (formalPolynomialValue x p)‖ ≤
      polynomialPresentationWeight p R *
        ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ)) := by
  rw [← formalPolynomialDerivative_iterate_evaluation x D hD Q hEval]
  exact (formalPolynomialValue_norm_le x _ R hR hx).trans
    (formalPolynomialDerivative_iterate_weight Q p R K L e hR hK hQ hdeg hp j)

end CStarAbsorption
