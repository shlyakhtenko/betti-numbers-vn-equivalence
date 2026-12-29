import CStarAbsorption.PolynomialReplacement

/-! # Evaluation intertwines formal polynomial differentiation -/
namespace CStarAbsorption

variable {I A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def formalPolynomialValue (x : I → A) (p : List (ℂ × List I)) : A :=
  (p.map (fun t => t.1 • (t.2.map x).prod)).sum

theorem formalPolynomialValue_append (x : I → A) (p q : List (ℂ × List I)) :
    formalPolynomialValue x (p ++ q) = formalPolynomialValue x p +
      formalPolynomialValue x q := by
  simp [formalPolynomialValue]

theorem formalPolynomialValue_flatMap {J : Type*} (x : I → A) (l : List J)
    (f : J → List (ℂ × List I)) :
    formalPolynomialValue x (l.flatMap f) = (l.map (fun j => formalPolynomialValue x (f j))).sum := by
  induction l with
  | nil => simp [formalPolynomialValue]
  | cons j l ih => simp [List.flatMap_cons, formalPolynomialValue_append, ih]

theorem formalPolynomialValue_context (x : I → A) (u v : List I)
    (p : List (ℂ × List I)) :
    formalPolynomialValue x (p.map (fun t => (t.1, u ++ t.2 ++ v))) =
      (u.map x).prod * formalPolynomialValue x p * (v.map x).prod := by
  induction p with
  | nil => simp [formalPolynomialValue]
  | cons t p ih =>
    simpa only [formalPolynomialValue, List.map_cons, List.sum_cons, List.map_append,
      List.prod_append, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      using congrArg (fun a => t.1 • ((u.map x).prod * (t.2.map x).prod *
        (v.map x).prod) + a) ih

theorem formalPolynomialValue_scale (x : I → A) (c : ℂ)
    (p : List (ℂ × List I)) :
    formalPolynomialValue x (p.map (fun t => (c * t.1, t.2))) =
      c • formalPolynomialValue x p := by
  induction p with
  | nil => simp [formalPolynomialValue]
  | cons t p ih =>
    simpa only [formalPolynomialValue, List.map_cons, List.sum_cons, smul_add, mul_smul]
      using congrArg (fun a => c • (t.1 • (t.2.map x).prod) + a) ih

theorem formalWordDerivative_evaluation (x : I → A) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (Q : I → List (ℂ × List I)) (hQ : ∀ i, formalPolynomialValue x (Q i) = D (x i))
    (w : List I) :
    formalPolynomialValue x (formalWordDerivative Q w) = D (w.map x).prod := by
  rw [wordDerivation_prod D hD, wordCuts_map]
  simp only [formalWordDerivative, formalPolynomialValue_flatMap,
    formalPolynomialValue_context, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun t _ => by rw [hQ]))

theorem formalPolynomialDerivative_evaluation (x : I → A) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (Q : I → List (ℂ × List I)) (hQ : ∀ i, formalPolynomialValue x (Q i) = D (x i))
    (p : List (ℂ × List I)) :
    formalPolynomialValue x (formalPolynomialDerivative Q p) = D (formalPolynomialValue x p) := by
  simp only [formalPolynomialDerivative, formalPolynomialValue_flatMap,
    formalPolynomialValue_scale, formalWordDerivative_evaluation x D hD Q hQ]
  simp only [formalPolynomialValue, map_list_sum, List.map_map, Function.comp_def, map_smul]

theorem formalPolynomialDerivative_iterate_evaluation (x : I → A) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (Q : I → List (ℂ × List I)) (hQ : ∀ i, formalPolynomialValue x (Q i) = D (x i))
    (p : List (ℂ × List I)) (j : ℕ) :
    formalPolynomialValue x ((formalPolynomialDerivative Q)^[j] p) =
      (D : A → A)^[j] (formalPolynomialValue x p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      formalPolynomialDerivative_evaluation x D hD Q hQ, ih]

end CStarAbsorption
