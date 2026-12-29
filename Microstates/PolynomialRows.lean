import Microstates.TracialAction
import Microstates.RealPolynomial

/-! The real subspace of polynomial combinations of the rows and its closure. -/
namespace Microstates.PolynomialRows
open scoped ComplexOrder
open PolynomialAction RealPolynomial TracialAction AlgebraAction
noncomputable section
variable {n l m : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (V : Fin m → τ.GNS)

def scale (r : ℝ) (P : List (Term n m l)) := P.map fun p => {p with z := (r : ℂ) * p.z}

theorem real_scale (r : ℝ) {P : List (Term n m l)} (hp : real P) : real (scale r P) := by
  intro B _ _ _ _ Y u hy hu i
  have eq (L : List (Term n m l)) : act Y (scale r L) u i = (r : ℂ) • act Y L u i := by
    induction L with
    | nil => simp [scale, act]
    | cons p L ih =>
      change act Y (_ :: scale r L) u i = _
      rw [cons, cons, Pi.add_apply, Pi.add_apply, ih, smul_add]
      by_cases h : i = p.i <;> simp [single,h,smul_smul]
  rw [eq]
  unfold IsSelfAdjoint
  rw [star_smul, (hp Y u hy hu i).star_eq, Complex.star_def, Complex.conj_ofReal]

theorem real_append {P Q : List (Term n m l)} (hP : real P) (hQ : real Q) : real (P ++ Q) := by
  intro B _ _ _ _ Y u hy hu i
  rw [AlgebraAction.append, Pi.add_apply]
  exact (hP Y u hy hu i).add (hQ Y u hy hu i)

theorem real_nil : real ([] : List (Term n m l)) := by
  intro B _ _ _ _ Y u hy hu i
  simp [act, IsSelfAdjoint]

theorem action_append (P Q : List (Term n m l)) (i : Fin l) :
    action τ X (P ++ Q) V i = action τ X P V i + action τ X Q V i := by
  induction P with
  | nil => simp [action]
  | cons p P ih => rw [List.cons_append, action, action, ih, add_assoc]

theorem action_scale (r : ℝ) (P : List (Term n m l)) (i : Fin l) :
    action τ X (scale r P) V i = r • action τ X P V i := by
  induction P with
  | nil => simp [action,scale]
  | cons p P ih =>
    change action τ X (_ :: scale r P) V i = _
    rw [action, action, ih, smul_add]
    by_cases h : i = p.i <;> simp [h]
    rw [mul_smul, Complex.coe_smul]

def rows : Submodule ℝ τ.GNS where
  carrier := {v | ∃ P : List (Term n m 1), real P ∧ action τ X P V 0 = v}
  zero_mem' := ⟨[],real_nil,rfl⟩
  add_mem' := by
    rintro _ _ ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩
    exact ⟨P ++ Q,real_append hP hQ,action_append τ X V P Q 0⟩
  smul_mem' := by
    rintro r _ ⟨P,hP,rfl⟩
    exact ⟨scale r P,real_scale r hP,action_scale τ X V r P 0⟩

def place (j : Fin l) (P : List (Term n m 1)) : List (Term n m l) :=
  P.map fun p => ⟨j,p.j,p.a,p.b,p.z⟩

theorem real_place (j : Fin l) {P : List (Term n m 1)} (hp : real P) : real (place j P) := by
  intro B _ _ _ _ Y u hy hu i
  have eq (L : List (Term n m 1)) :
      act Y (place j L) u i = if i = j then act Y L u 0 else 0 := by
    induction L with
    | nil => simp [place,act]
    | cons p L ih =>
      change act Y (_ :: place j L) u i = _
      rw [cons, cons, Pi.add_apply, Pi.add_apply, ih]
      by_cases h : i = j <;> simp [single,h,Subsingleton.elim p.i 0]
  rw [eq]
  split
  · exact hp Y u hy hu 0
  · simp [IsSelfAdjoint]

theorem action_place (j : Fin l) (P : List (Term n m 1)) (i : Fin l) :
    action τ X (place j P) V i = if i = j then action τ X P V 0 else 0 := by
  induction P with
  | nil => simp [place,action]
  | cons p P ih =>
    change action τ X (_ :: place j P) V i = _
    rw [action, action, ih]
    by_cases h : i = j <;> simp [h,Subsingleton.elim p.i 0]

abbrev Tests (n m l : ℕ) := {P : List (Term n m l) // real P}

theorem assemble (v : Fin l → τ.GNS) (hv : ∀ i, v i ∈ rows τ X V) :
    ∃ P : Tests n m l, action τ X P.val V = v := by
  have aux (s : Finset (Fin l)) : ∃ P : Tests n m l, ∀ i,
      action τ X P.val V i = if i ∈ s then v i else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨[],real_nil⟩,fun i => by simp [action]⟩
    | @insert j s hj ih =>
      obtain ⟨Q,hQ⟩ := ih
      obtain ⟨P,hP,hpj⟩ := hv j
      refine ⟨⟨place j P ++ Q.val,real_append (real_place j hP) Q.property⟩,fun i => ?_⟩
      rw [action_append, action_place, hQ, hpj]
      by_cases h : i = j
      · subst i; simp [hj]
      · simp [h]
  obtain ⟨P,hP⟩ := aux Finset.univ
  exact ⟨P,funext fun i => by simpa using hP i⟩

theorem dense (v : Fin l → τ.GNS)
    (hv : ∀ i, v i ∈ (rows τ X V).topologicalClosure) :
    v ∈ closure (Set.range fun P : Tests n m l => action τ X P.val V) := by
  apply closure_mono (s := Set.pi Set.univ fun _ : Fin l => (rows τ X V : Set τ.GNS))
  · exact fun u hu => assemble τ X V u (fun i => hu i (Set.mem_univ _))
  · rw [closure_pi_set]
    exact fun i _ => hv i

end
end Microstates.PolynomialRows
