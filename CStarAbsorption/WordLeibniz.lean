import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.List

/-! # Finite-word Leibniz sums and cyclic trace assembly -/
namespace CStarAbsorption

/-- Every position of a word, retaining its prefix, letter and suffix. -/
def wordCuts {A : Type*} : List A → List (List A × A × List A)
  | [] => []
  | a :: l => ([], a, l) :: (wordCuts l).map (fun t => (a :: t.1, t.2))

theorem mem_wordCuts {A : Type*} (l p : List A) (a : A) (q : List A) :
    (p, a, q) ∈ wordCuts l ↔ l = p ++ a :: q := by
  induction l generalizing p <;> cases p <;> simp_all [wordCuts, eq_comm, and_comm]

theorem wordCuts_map {X Y : Type*} (f : X → Y) (w : List X) :
    wordCuts (w.map f) = (wordCuts w).map
      (fun t => (t.1.map f, f t.2.1, t.2.2.map f)) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordCuts, ih, List.map_map, Function.comp_def]

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable (D : A →ₗ[ℂ] A) (hD : ∀ a b, D (a * b) = a * D b + D a * b)

include hD

theorem wordDerivation_one : D 1 = 0 :=
  add_left_cancel (by simpa using (hD 1 1).symm : D 1 + D 1 = D 1 + 0)

theorem wordDerivation_prod (l : List A) :
    D l.prod = ((wordCuts l).map (fun t => t.1.prod * D t.2.1 * t.2.2.prod)).sum := by
  induction l with
  | nil => simp [wordCuts, wordDerivation_one D hD]
  | cons a l ih =>
    simp only [mul_assoc] at ih
    simp only [List.prod_cons, hD, wordCuts, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.prod_nil, one_mul, mul_assoc,
      List.sum_map_mul_left, ← ih, add_comm]

theorem wordDerivation_trace_prod (φ : A →ₗ[ℂ] ℂ)
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) (l : List A) :
    φ (D l.prod) = ((wordCuts l).map
      (fun t => φ (D t.2.1 * (t.2.2 ++ t.1).prod))).sum := by
  simp only [wordDerivation_prod D hD, map_list_sum, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left (fun t _ => by
    simpa only [List.prod_append, mul_assoc] using
      hφ t.1.prod (D t.2.1 * t.2.2.prod)))

theorem wordDerivation_trace_zero (φ : A →ₗ[ℂ] ℂ)
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) (l : List A)
    (hcut : ∀ p a q, l = p ++ a :: q → φ (D a * (q ++ p).prod) = 0) :
    φ (D l.prod) = 0 := by
  rw [wordDerivation_trace_prod D hD φ hφ l]
  exact List.sum_eq_zero (fun z hz => Exists.elim (List.mem_map.mp hz) (fun t ht =>
    ht.2 ▸ hcut t.1 t.2.1 t.2.2 ((mem_wordCuts l t.1 t.2.1 t.2.2).mp ht.1)))

end CStarAbsorption
