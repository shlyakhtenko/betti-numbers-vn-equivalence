import Microstates.MatrixAction
import Microstates.ComplexTrace
import Microstates.SpectralTransfer

/-! Polynomial left and right multiplications on complex matrix tuples. -/
namespace Microstates.PolynomialAction
open ComplexTrace MatrixTuple MicrostateProfile
noncomputable section
variable {n m l r N : ℕ}

structure Term (n m l : ℕ) where
  i : Fin l
  j : Fin m
  a : List (Fin n)
  b : List (Fin n)
  z : ℂ

def Term.eval (p : Term n m l) (x : Fin n → Mat N) : Full m N →ₗ[ℂ] Full l N :=
  p.z • ((LinearMap.single ℂ (fun _ : Fin l => Mat N) p.i).comp
    ((MatrixAction.action (word x p.a) (word x p.b)).comp (LinearMap.proj p.j)))

theorem Term.apply (p : Term n m l) (x : Fin n → Mat N) (v : Full m N) (k : Fin l) :
    p.eval x v k = if k = p.i then p.z • (word x p.a * v p.j * word x p.b) else 0 := by
  change p.z • Pi.single (M := fun _ : Fin l => Mat N) p.i (word x p.a * v p.j * word x p.b) k = _
  by_cases h : k = p.i
  · subst k; simp
  · simp [h]

def Term.mul (p : Term n l r) (q : Term n m l) : Term n m r :=
  ⟨p.i,q.j,p.a ++ q.a,q.b ++ p.b,if p.j = q.i then p.z * q.z else 0⟩

theorem Term.compose (p : Term n l r) (q : Term n m l) (x : Fin n → Mat N) :
    (p.mul q).eval x = (p.eval x).comp (q.eval x) := by
  apply LinearMap.ext
  intro v
  funext k
  by_cases h : p.j = q.i <;>
    simp [LinearMap.comp_apply, Term.apply, Term.mul, word, h,
      smul_smul, mul_assoc]

theorem Term.trace (p : Term n m m) (x : Fin n → Mat N) :
    LinearMap.trace ℂ _ (p.eval x) / (N : ℂ)^2 =
      if p.j = p.i then p.z * (tr (word x p.a) * tr (word x p.b)) else 0 := by
  let U := LinearMap.single ℂ (fun _ : Fin m => Mat N) p.i
  let V : Full m N →ₗ[ℂ] Mat N :=
    (MatrixAction.action (word x p.a) (word x p.b)).comp (LinearMap.proj p.j)
  change LinearMap.trace ℂ _ (p.z • U.comp V) / _ = _
  rw [map_smul, LinearMap.trace_comp_comm' V U, smul_eq_mul, mul_div_assoc]
  by_cases h : p.j = p.i
  · have he : V.comp U = MatrixAction.action (word x p.a) (word x p.b) := by
      apply LinearMap.ext
      intro v
      change MatrixAction.action (word x p.a) (word x p.b) (Pi.single (M := fun _ : Fin m => Mat N) p.i v p.j) = _
      rw [h, Pi.single_eq_same]
    rw [he, MatrixAction.normalized, if_pos h]
  · have he : V.comp U = 0 := by
      apply LinearMap.ext
      intro v
      change MatrixAction.action (word x p.a) (word x p.b) (Pi.single (M := fun _ : Fin m => Mat N) p.i v p.j) = 0
      rw [Pi.single_eq_of_ne h, map_zero]
    rw [he, map_zero, zero_div, mul_zero, if_neg h]

def evaluate (P : List (Term n m l)) (x : Fin n → Mat N) : Full m N →ₗ[ℂ] Full l N :=
  (P.map (fun p => p.eval x)).sum

@[simp] theorem eval_cons (p : Term n m l) (P : List (Term n m l)) (x : Fin n → Mat N) :
    evaluate (p :: P) x = p.eval x + evaluate P x := by simp [evaluate]

def product (P : List (Term n l r)) (Q : List (Term n m l)) :=
  P.flatMap fun p => Q.map fun q => p.mul q

theorem eval_product (P : List (Term n l r)) (Q : List (Term n m l)) (x : Fin n → Mat N) :
    evaluate (product P Q) x = (evaluate P x).comp (evaluate Q x) := by
  have aux (p : Term n l r) : evaluate (Q.map p.mul) x = (p.eval x).comp (evaluate Q x) := by
    induction Q with
    | nil => simp [evaluate]
    | cons q Q ih => rw [List.map_cons, eval_cons, eval_cons, ih, Term.compose, LinearMap.comp_add]
  have app (A B : List (Term n m r)) : evaluate (A ++ B) x = evaluate A x + evaluate B x := by
    simp [evaluate]
  induction P with
  | nil => simp [product, evaluate]
  | cons p P ih =>
    change evaluate (Q.map p.mul ++ product P Q) x = _
    rw [app, aux, ih, eval_cons, LinearMap.add_comp]

open Filter Topology SpectralTransfer
variable {A : Type*} [Semiring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (R : ℝ)

def value (P : List (Term n m m)) : ℂ :=
  (P.map fun p => if p.j = p.i then p.z * (τ (word X p.a) * τ (word X p.b)) else 0).sum

theorem trace_tendsto (hτ : τ 1 = 1) (P : List (Term n m m)) :
    Tendsto (fun z => LinearMap.trace ℂ _ (evaluate P (matrix z.2)) / (z.1 : ℂ)^2)
      (accurate τ X R) (𝓝 (value τ X P)) := by
  induction P with
  | nil => simp [evaluate, value, tendsto_const_nhds]
  | cons p P ih =>
    simp only [eval_cons, map_add, add_div, Term.trace, value, List.map_cons, List.sum_cons]
    refine Tendsto.add ?_ ih
    by_cases h : p.j = p.i
    · simp only [if_pos h]
      exact tendsto_const_nhds.mul ((word_tendsto τ X R hτ p.a).mul (word_tendsto τ X R hτ p.b))
    · simp only [if_neg h]
      exact tendsto_const_nhds

theorem real_trace_tendsto (hτ : τ 1 = 1) (P : List (Term n m m))
    (T : ∀ N, Space n N → Module.End ℝ (Space m N))
    (h : ∀ N x u, evaluate P (matrix x) (incl u) = incl (T N x u)) :
    Tendsto (fun z => LinearMap.trace ℝ _ (T z.1 z.2) / (z.1 : ℝ)^2)
      (accurate τ X R) (𝓝 (value τ X P).re) := by
  apply ((Complex.continuous_re.tendsto _).comp (trace_tendsto τ X R hτ P)).congr'
  filter_upwards with z
  simp only [Function.comp_apply, ComplexTrace.compare (T z.1 z.2) _ (h z.1 z.2),
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Expand the positive powers, starting at exponent one. -/
def powers (P : List (Term n m m)) : ℕ → List (Term n m m)
  | 0 => P
  | k+1 => product (powers P k) P

theorem extends_power (P : List (Term n m m)) (x : Fin n → Mat N)
    (T : Module.End ℝ (Space m N)) (h : ∀ u, evaluate P x (incl u) = incl (T u))
    (k : ℕ) (u : Space m N) :
    evaluate (powers P k) x (incl u) = incl ((T ^ (k+1)) u) := by
  induction k generalizing u with
  | zero => simpa [powers] using h u
  | succ k ih =>
    rw [powers, eval_product, LinearMap.comp_apply, h, ih, pow_succ T (k+1), Module.End.mul_apply]

open MeasureTheory ContinuousLinearMap

theorem gramMoments (hτ : τ 1 = 1) (P : List (Term n m m))
    (Q : GaussianPacking.Family n m) (μ : Measure ℝ)
    (h : ∀ N x u, evaluate P (matrix x) (incl u) = incl (adjoint (Q N x) (Q N x u)))
    (mass : (∫ t, t ^ (0 : ℕ) ∂μ) = (m : ℝ))
    (hm : ∀ k : ℕ, (∫ t, t ^ (k+1) ∂μ) = (value τ X (powers P k)).re) :
    GramMoments τ X R Q μ := by
  intro k
  cases k with
  | zero =>
    rw [mass]
    apply tendsto_const_nhds.congr'
    filter_upwards [(size_tendsto τ X R).eventually (eventually_gt_atTop 0)] with z hz
    have hn : (z.1 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < z.1 from hz).ne'
    simp [gramMoment, LinearMap.trace_one, MatrixTuple.finrank, hn]
  | succ k =>
    rw [hm k]
    exact real_trace_tendsto τ X R hτ (powers P k)
      (fun N x => ((adjoint (Q N x)).comp (Q N x)).toLinearMap ^ (k+1))
      (fun N x => extends_power P (matrix x) ((adjoint (Q N x)).comp (Q N x)).toLinearMap
        (h N x) k)

end
end Microstates.PolynomialAction
