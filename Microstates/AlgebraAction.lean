import Microstates.RowTest

/-! Polynomial tensors acting on tuples in the ambient tracial algebra. -/
namespace Microstates.AlgebraAction
open PolynomialAction MicrostateProfile GramAction RowTest
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A] {m n l r : ℕ} (X : Fin n → A)

def single (p : Term n m l) (u : Fin m → A) (i : Fin l) :=
  if i = p.i then p.z • (word X p.a * u p.j * word X p.b) else 0

def act (P : List (Term n m l)) (u : Fin m → A) :=
  (P.map fun p => single X p u).sum

@[simp] theorem cons (p : Term n m l) (P : List (Term n m l)) (u : Fin m → A) :
    act X (p :: P) u = single X p u + act X P u := by simp [act]

theorem append (P Q : List (Term n m l)) (u : Fin m → A) :
    act X (P ++ Q) u = act X P u + act X Q u := by simp [act]

theorem composition (P : List (Term n l r)) (Q : List (Term n m l)) (u : Fin m → A) :
    act X (product P Q) u = act X P (act X Q u) := by
  have aux (p : Term n l r) : act X (Q.map p.mul) u = single X p (act X Q u) := by
    induction Q with
    | nil => funext i; simp [act, single]
    | cons q Q ih =>
      rw [List.map_cons, cons, ih, cons]
      funext i
      by_cases h : p.j = q.i <;> by_cases hi : i = p.i <;>
        simp [single, hi, h, Term.mul, word, mul_add, add_mul, smul_add,
          smul_smul, mul_assoc]
  induction P with
  | nil => simp [product, act]
  | cons p P ih =>
    change act X (Q.map p.mul ++ product P Q) u = _
    rw [append, aux, ih, cons]

theorem residual_apply (U : List (Term n n m)) (P : List (Term n m n)) (u : Fin m → A) :
    act X (residual U P) u = u - act X U (act X P u) := by
  have one : act X (RowTest.identity n m) u = u := by
    funext i
    simp [RowTest.identity, act, List.map_ofFn, List.sum_ofFn, Finset.sum_apply, single]
  have neg (L : List (Term n m m)) :
      act X (L.map fun p => {p with z := -p.z}) u = -act X L u := by
    induction L with
    | nil => simp [act]
    | cons p L ih =>
      rw [List.map_cons, cons, ih, cons, neg_add]
      funext i
      by_cases h : i = p.i <;> simp [single,h]
  rw [RowTest.residual, append, one, neg, composition, sub_eq_add_neg]

variable (τ : A →ₗ[ℂ] ℂ)

def pair (u v : Fin m → A) := ∑ i, τ (u i * v i)

theorem pair_add (u v w : Fin m → A) : pair τ u (v+w) = pair τ u v + pair τ u w := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_single (p : Term n m l) (u : Fin m → A) (v : Fin l → A) :
    pair τ v (single X p u) = p.z * τ (v p.i * (word X p.a * u p.j * word X p.b)) := by
  unfold pair
  rw [Finset.sum_eq_single p.i]
  · simp [single]
  · intro i _ hi
    simp [single, hi]
  · simp

theorem pairing (htr : ∀ a b, τ (a*b) = τ (b*a)) (P : List (Term n m l))
    (u : Fin m → A) (v : Fin l → A) :
    pair τ u (act X (P.map transpose) v) = pair τ v (act X P u) := by
  induction P with
  | nil => simp [act, pair]
  | cons p P ih =>
    rw [List.map_cons, cons, cons, pair_add, pair_add, ih, pair_single, pair_single]
    simp only [transpose, mul_assoc]
    rw [← mul_assoc (u p.j) (word X p.b), htr, mul_assoc]

/-- Only mixed moments with two noise variables enter the residual test. -/
def covariance (S : Fin m → A) : Prop :=
  ∀ (i j : Fin m) (a b : List (Fin n)),
    τ (S i * (word X a * S j * word X b)) =
      if j = i then τ (word X a) * τ (word X b) else 0

theorem diagonal {S : Fin m → A} (hs : covariance X τ S) (P : List (Term n m m)) :
    pair τ S (act X P S) = value τ X P := by
  induction P with
  | nil => simp [act, pair, value]
  | cons p P ih =>
    rw [cons, pair_add, pair_single, hs, ih]
    by_cases h : p.j = p.i <;> simp [value,h]

theorem square (htr : ∀ a b, τ (a*b) = τ (b*a)) {S : Fin m → A}
    (hs : covariance X τ S) (P : List (Term n m l)) :
    value τ X (gram P) = ∑ i, τ (act X P S i * act X P S i) := by
  rw [← diagonal X τ hs, gram, composition, pairing X τ htr]
  rfl

theorem residual_cost (htr : ∀ a b, τ (a*b) = τ (b*a)) {S : Fin m → A}
    (hs : covariance X τ S) (U : List (Term n n m)) (P : List (Term n m n)) :
    cost τ X U P = ∑ i, (τ ((S i - act X U (act X P S) i)^2)).re := by
  rw [cost, square X τ htr hs, residual_apply, Complex.re_sum]
  simp only [Pi.sub_apply, sq]

end
end Microstates.AlgebraAction
