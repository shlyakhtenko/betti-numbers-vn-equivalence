import Microstates.PolynomialAction

/-! The transpose for the bilinear trace pairing restricts to the real adjoint. -/
namespace Microstates.GramAction
open PolynomialAction ComplexTrace MatrixTuple MicrostateProfile
open scoped RealInnerProductSpace Matrix ComplexConjugate
noncomputable section
variable {n m l N : ℕ}

def pair (u v : Full m N) : ℂ := ∑ i, tr (u i * v i)

theorem pair_comm (u v : Full m N) : pair u v = pair v u := by
  unfold pair tr
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_comm]

theorem pair_add (u v w : Full m N) : pair (u + v) w = pair u w + pair v w := by
  simp [pair, tr, add_mul, add_div, Finset.sum_add_distrib]

theorem pair_smul (z : ℂ) (u v : Full m N) : pair (z • u) v = z * pair u v := by
  simp [pair, tr, Finset.mul_sum, mul_div_assoc]

theorem pair_sq (u : Space m N) : pair (incl u) (incl u) = (↑‖u‖ : ℂ)^2 := by
  change (∑ i, tr (matrix u i * matrix u i)) = _
  rw [← Complex.ofReal_pow, MatrixTuple.norm_sq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq]
  have e : conj (tr (matrix u i * matrix u i)) = tr (matrix u i * matrix u i) := by
    rw [tr, map_div₀, map_natCast, ← Complex.star_def, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, (hermitian u i).eq]
  exact (Complex.conj_eq_iff_re.mp e).symm

theorem pair_real (u v : Space m N) : pair (incl u) (incl v) = (↑⟪u,v⟫ : ℂ) := by
  have h := pair_sq (u + v)
  rw [map_add, pair_add, pair_comm (incl u), pair_comm (incl v), pair_add, pair_add,
    pair_comm (incl v) (incl u), pair_sq, pair_sq, ← Complex.ofReal_pow ‖u+v‖,
    norm_add_sq_real] at h
  push_cast at h
  linear_combination h / 2

theorem separates (u v : Full m N)
    (h : ∀ a : Space m N, pair u (incl a) = pair v (incl a)) : u = v := by
  obtain ⟨a,b,hab⟩ := decompose (u-v)
  have hz (c : Space m N) : (↑⟪a,c⟫ : ℂ) + Complex.I * ↑⟪b,c⟫ = 0 := by
    rw [← pair_real, ← pair_real, ← pair_smul, ← pair_add, ← hab, sub_eq_add_neg,
      ← neg_one_smul ℂ v, pair_add, pair_smul, h c]
    ring
  have ha := congrArg Complex.re (hz a)
  have hb := congrArg Complex.im (hz b)
  simp only [Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add] at ha hb
  simp at ha hb
  apply sub_eq_zero.mp
  simp [hab, ha, hb]
def transpose (p : Term n m l) : Term n l m := ⟨p.j,p.i,p.b,p.a,p.z⟩

theorem pair_eval (p : Term n m l) (x : Fin n → Mat N) (u : Full m N) (v : Full l N) :
    pair (p.eval x u) v = p.z * tr (word x p.a * u p.j * word x p.b * v p.i) := by
  unfold pair
  rw [Finset.sum_eq_single p.i]
  · simp [Term.apply, tr, mul_div_assoc]
  · intro i _ hi
    simp [Term.apply, hi, tr]
  · simp

theorem transpose_pair (P : List (Term n m l)) (x : Fin n → Mat N)
    (u : Full m N) (v : Full l N) :
    pair (evaluate (P.map transpose) x v) u = pair (evaluate P x u) v := by
  induction P with
  | nil => simp [evaluate, pair, tr]
  | cons p P ih =>
    rw [List.map_cons, eval_cons, eval_cons, LinearMap.add_apply, LinearMap.add_apply,
      pair_add, pair_add, ih, pair_eval, pair_eval]
    simp only [transpose, tr, mul_assoc]
    rw [← mul_assoc (word x p.b) (v p.i), Matrix.trace_mul_comm, mul_assoc]

open ContinuousLinearMap

theorem adjoint_eval (P : List (Term n m l)) (x : Fin n → Mat N)
    (Q : Space m N →L[ℝ] Space l N)
    (h : ∀ u, evaluate P x (incl u) = incl (Q u)) (v : Space l N) :
    evaluate (P.map transpose) x (incl v) = incl (adjoint Q v) := by
  apply separates
  intro u
  rw [transpose_pair, h, pair_real, pair_real, adjoint_inner_left, real_inner_comm]

def gram (P : List (Term n m l)) := product (P.map transpose) P

theorem gram_eval (P : List (Term n m l)) (x : Fin n → Mat N)
    (Q : Space m N →L[ℝ] Space l N)
    (h : ∀ u, evaluate P x (incl u) = incl (Q u)) (u : Space m N) :
    evaluate (gram P) x (incl u) = incl (adjoint Q (Q u)) := by
  rw [gram, eval_product, LinearMap.comp_apply, h, adjoint_eval P x Q h]

open MeasureTheory SpectralTransfer

theorem gramMoments_of_polynomial {A : Type*} [Semiring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (R : ℝ) (hτ : τ 1 = 1)
    (P : List (Term n m n)) (Q : GaussianPacking.Family n m) (μ : Measure ℝ)
    (h : ∀ N x u, evaluate P (matrix x) (incl u) = incl (Q N x u))
    (mass : (∫ t, t ^ (0 : ℕ) ∂μ) = (m : ℝ))
    (hm : ∀ k : ℕ, (∫ t, t ^ (k+1) ∂μ) = (value τ X (powers (gram P) k)).re) :
    GramMoments τ X R Q μ :=
  gramMoments τ X R hτ (gram P) Q μ
    (fun N x => gram_eval P (matrix x) (Q N x) (h N x)) mass hm

end
end Microstates.GramAction
