import CStarAbsorption.WordLeibniz
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic

/-! # Operator-norm estimates on finite polynomial words -/
namespace CStarAbsorption

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]

omit [NormedAlgebra ℂ A] in
theorem polynomialWord_norm_le (w : List A) (R : ℝ) (hR : 0 ≤ R)
    (hw : ∀ a ∈ w, ‖a‖ ≤ R) : ‖w.prod‖ ≤ R ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    exact (norm_mul_le a w.prod).trans ((mul_le_mul (hw a (by simp))
      (ih (fun b hb => hw b (by simp [hb]))) (norm_nonneg _) hR).trans_eq (mul_comm _ _))

theorem polynomialWord_derivation_norm_le (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (w : List A) (R K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hw : ∀ a ∈ w, ‖a‖ ≤ R) (hd : ∀ a ∈ w, ‖D a‖ ≤ K * R) :
    ‖D w.prod‖ ≤ K * w.length * R ^ w.length := by
  induction w with
  | nil => simp [wordDerivation_one D hD]
  | cons a w ih =>
    have ha := hw a (by simp)
    have hda := hd a (by simp)
    have hwt : ∀ b ∈ w, ‖b‖ ≤ R := fun b hb => hw b (by simp [hb])
    have hdt : ∀ b ∈ w, ‖D b‖ ≤ K * R := fun b hb => hd b (by simp [hb])
    have hprod := polynomialWord_norm_le w R hR hwt
    have hder := ih hwt hdt
    calc
      ‖D (a :: w).prod‖ ≤ ‖a‖ * ‖D w.prod‖ + ‖D a‖ * ‖w.prod‖ := by
        simp only [List.prod_cons, hD]
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ R * (K * w.length * R ^ w.length) + (K * R) * R ^ w.length :=
        add_le_add (mul_le_mul ha hder (norm_nonneg _) hR)
          (mul_le_mul hda hprod (norm_nonneg _) (mul_nonneg hK hR))
      _ = K * (a :: w).length * R ^ (a :: w).length := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

noncomputable def polynomialPresentationValue (p : List (ℂ × List A)) : A :=
  (p.map (fun t => t.1 • t.2.prod)).sum

noncomputable def polynomialPresentationWeight (p : List (ℂ × List A)) (R : ℝ) : ℝ :=
  (p.map (fun t => ‖t.1‖ * R ^ t.2.length)).sum

theorem polynomialPresentation_norm_le (p : List (ℂ × List A)) (R : ℝ) (hR : 0 ≤ R)
    (hw : ∀ t ∈ p, ∀ a ∈ t.2, ‖a‖ ≤ R) :
    ‖polynomialPresentationValue p‖ ≤ polynomialPresentationWeight p R := by
  induction p with
  | nil => simp [polynomialPresentationValue, polynomialPresentationWeight]
  | cons t p ih =>
    have ht := polynomialWord_norm_le t.2 R hR (hw t (by simp))
    have hp := ih (fun u hu => hw u (by simp [hu]))
    calc
      ‖polynomialPresentationValue (t :: p)‖ ≤
          ‖t.1‖ * ‖t.2.prod‖ + ‖polynomialPresentationValue p‖ := by
        simpa only [polynomialPresentationValue, List.map_cons, List.sum_cons, norm_smul]
          using norm_add_le (t.1 • t.2.prod) (polynomialPresentationValue p)
      _ ≤ ‖t.1‖ * R ^ t.2.length + polynomialPresentationWeight p R :=
        add_le_add (mul_le_mul_of_nonneg_left ht (norm_nonneg _)) hp
      _ = polynomialPresentationWeight (t :: p) R := rfl

theorem polynomialPresentation_derivation_norm_le (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (p : List (ℂ × List A)) (R K : ℝ) (L : ℕ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hw : ∀ t ∈ p, ∀ a ∈ t.2, ‖a‖ ≤ R)
    (hd : ∀ t ∈ p, ∀ a ∈ t.2, ‖D a‖ ≤ K * R)
    (hl : ∀ t ∈ p, t.2.length ≤ L) :
    ‖D (polynomialPresentationValue p)‖ ≤ K * L * polynomialPresentationWeight p R := by
  induction p with
  | nil => simp [polynomialPresentationValue, polynomialPresentationWeight]
  | cons t p ih =>
    have ht := polynomialWord_derivation_norm_le D hD t.2 R K hR hK
      (hw t (by simp)) (hd t (by simp))
    have hn : (t.2.length : ℝ) ≤ L := by exact_mod_cast hl t (by simp)
    have ht' : ‖D t.2.prod‖ ≤ K * L * R ^ t.2.length :=
      ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hK)
        (pow_nonneg hR _))
    have hp := ih (fun u hu => hw u (by simp [hu]))
      (fun u hu => hd u (by simp [hu])) (fun u hu => hl u (by simp [hu]))
    calc
      ‖D (polynomialPresentationValue (t :: p))‖ ≤
          ‖t.1‖ * ‖D t.2.prod‖ + ‖D (polynomialPresentationValue p)‖ := by
        simp only [polynomialPresentationValue, List.map_cons, List.sum_cons, map_add,
          map_smul]
        simpa only [norm_smul] using
          norm_add_le (t.1 • D t.2.prod)
            (D ((p.map (fun u => u.1 • u.2.prod)).sum))
      _ ≤ ‖t.1‖ * (K * L * R ^ t.2.length) +
          K * L * polynomialPresentationWeight p R :=
        add_le_add (mul_le_mul_of_nonneg_left ht' (norm_nonneg _)) hp
      _ = K * L * polynomialPresentationWeight (t :: p) R := by
        simp only [polynomialPresentationWeight, List.map_cons, List.sum_cons]
        ring

end CStarAbsorption
