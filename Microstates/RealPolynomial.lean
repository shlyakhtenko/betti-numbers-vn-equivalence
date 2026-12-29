import Microstates.AlgebraAction

/-! Symmetrize a tensor polynomial simultaneously in the ambient algebra
and in every matrix evaluation. -/
namespace Microstates.RealPolynomial
open PolynomialAction AlgebraAction MicrostateProfile MatrixTuple ComplexTrace
noncomputable section
variable {n m l N : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def flip (p : Term n m l) : Term n m l :=
  ⟨p.i,p.j,p.b.reverse,p.a.reverse,star p.z⟩

def symm (P : List (Term n m l)) :=
  (P ++ P.map flip).map fun p => {p with z := (2 : ℂ)⁻¹ * p.z}

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem word_reverse {X : Fin n → A} (hx : ∀ i, IsSelfAdjoint (X i)) (a : List (Fin n)) :
    word X a.reverse = star (word X a) := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [word_cons, star_mul, (hx i).star_eq, ← ih]
    simp [word]

theorem flip_apply {X : Fin n → A} (hx : ∀ i, IsSelfAdjoint (X i))
    {u : Fin m → A} (hu : ∀ i, IsSelfAdjoint (u i)) (P : List (Term n m l)) (i : Fin l) :
    act X (P.map flip) u i = star (act X P u i) := by
  induction P with
  | nil => simp [act]
  | cons p P ih =>
    rw [List.map_cons, cons, cons, Pi.add_apply, Pi.add_apply, star_add, ih]
    by_cases hi : i = p.i <;>
      simp [single, flip, hi, word_reverse hx, star_smul, (hu p.j).star_eq, mul_assoc]

theorem symm_apply {X : Fin n → A} (hx : ∀ i, IsSelfAdjoint (X i))
    {u : Fin m → A} (hu : ∀ i, IsSelfAdjoint (u i)) (P : List (Term n m l)) (i : Fin l) :
    act X (symm P) u i = (2 : ℂ)⁻¹ • (act X P u i + star (act X P u i)) := by
  have scale (L : List (Term n m l)) :
      act X (L.map fun p => {p with z := (2 : ℂ)⁻¹ * p.z}) u i =
        (2 : ℂ)⁻¹ • act X L u i := by
    induction L with
    | nil => simp [act]
    | cons p L ih =>
      rw [List.map_cons, cons, cons, Pi.add_apply, Pi.add_apply, smul_add, ih]
      by_cases hi : i = p.i <;> simp [single,hi,smul_smul]
  rw [symm, scale, AlgebraAction.append, Pi.add_apply, flip_apply hx hu]

def real (P : List (Term n m l)) : Prop :=
  ∀ {B : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (X : Fin n → B) (u : Fin m → B), (∀ i, IsSelfAdjoint (X i)) →
      (∀ i, IsSelfAdjoint (u i)) → ∀ i, IsSelfAdjoint (act X P u i)

theorem symm_real (P : List (Term n m l)) : real (symm P) := by
  intro B _ _ _ _ X u hx hu i
  rw [symm_apply hx hu]
  unfold IsSelfAdjoint
  simp [star_smul, add_comm]

theorem matrix_eval (x : Fin n → Mat N) (P : List (Term n m l)) (v : Full m N) :
    evaluate P x v = act x P v := by
  induction P with
  | nil => simp [evaluate,act]
  | cons p P ih =>
    rw [eval_cons, LinearMap.add_apply, cons, ih]
    congr 1
    exact funext (Term.apply p x v)

theorem represented {P : List (Term n m l)} (h : real P) :
    ∃ W, RowTest.represents P W := by
  have hs (N : ℕ) (x : Space n N) (u : Space m N) (i : Fin l) :
      IsSelfAdjoint (evaluate P (matrix x) (incl u) i) := by
    rw [matrix_eval]
    exact h (matrix x) (incl u) (fun j => (x j).property) (fun j => (u j).property) i
  let L (N : ℕ) (x : Space n N) : Space m N →ₗ[ℝ] Space l N :=
    { toFun := fun u i => ⟨_, hs N x u i⟩
      map_add' := by
        intro u v
        apply MatrixTuple.ext
        intro i
        change evaluate P (matrix x) (incl (u+v)) i =
          evaluate P (matrix x) (incl u) i + evaluate P (matrix x) (incl v) i
        rw [map_add, map_add, Pi.add_apply]
      map_smul' := by
        intro c u
        apply MatrixTuple.ext
        intro i
        change evaluate P (matrix x) (incl (c • u)) i = c • evaluate P (matrix x) (incl u) i
        rw [map_smul, ← Pi.smul_apply]
        exact congrFun (((evaluate P (matrix x)).restrictScalars ℝ).map_smul c (incl u)) i }
  exact ⟨fun N x => (L N x).toContinuousLinearMap, fun _ _ _ => rfl⟩

end
end Microstates.RealPolynomial
