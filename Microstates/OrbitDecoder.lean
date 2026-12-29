import Microstates.OrbitWord
import Microstates.OrbitTransport

namespace Microstates.OrbitDecoder
open MatrixTuple MatrixSize OrbitWord OrbitRate HilbertSchmidt
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n m N : ℕ}

def error (p : Fin n → Poly m) (x : Space n N) (y : Space m N) :=
  ∑ i, size (matrix x i - eval (matrix y) (p i))

theorem rotate (p : Fin n → Poly m) (x : Space n N) {y z : Space m N}
    (h : Conjugate y z) :
    ∃ a, Conjugate x a ∧ error p a z = error p x y := by
  obtain ⟨u,hu⟩ := h
  let a : Space n N := ofMatrices (fun i => (u : Mat N) * matrix x i * star (u : Mat N)) (by
    intro i
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(hermitian x i).eq,
      Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose,← mul_assoc])
  refine ⟨a,⟨u,fun _ => rfl⟩,Finset.sum_congr rfl fun i _ => ?_⟩
  rw [equivariant u hu,show matrix a i = (u : Mat N) * matrix x i * star (u : Mat N) from rfl,
    ← sub_mul,← mul_sub,show star (u : Mat N) = ((star u : unitary (Mat N)) : Mat N) from rfl,
    RelativeUnitary.isometry_right,RelativeUnitary.isometry]

theorem coord_sum (x : Space n N) : ‖x‖ ≤ ∑ i, size (matrix x i) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => nonneg _)).mp
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => nonneg _))
  simp only [MatrixSize.square,← Finset.sum_div,← hs_incl,hs_sq]
  exact le_rfl

theorem estimate (p : Fin n → Poly m) {R : ℝ} (hr : 0 ≤ R) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} (a b : Space n N) (z w : Space m N),
      (∀ i, ‖matrix z i‖ ≤ R) → (∀ i, ‖matrix w i‖ ≤ R) →
      dist a b ≤ error p a z + C * dist z w + error p b w := by
  choose c hc hl using fun i => lipschitz hr (p i)
  refine ⟨1 + ∑ i, c i,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hc i),?_⟩
  intro N a b z w hz hw
  rw [dist_eq_norm a b,add_mul,one_mul]
  refine (coord_sum _).trans (le_trans ?_ (add_le_add
    (add_le_add le_rfl (le_add_of_nonneg_left dist_nonneg)) le_rfl))
  rw [error,error,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [matrix_sub,show matrix a i - matrix b i =
    (matrix a i - eval (matrix z) (p i) +
      (eval (matrix z) (p i) - eval (matrix w) (p i))) -
      (matrix b i - eval (matrix w) (p i)) by abel]
  exact (MatrixSize.sub _ _).trans (add_le_add ((MatrixSize.add _ _).trans
    (add_le_add le_rfl (hl i z w hz hw))) le_rfl)

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [Algebra ℂ B]
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (σ : B →ₗ[ℂ] ℂ) (Y : Fin m → B)
open Filter MicrostateProfile

def Approx : Prop :=
  ∀ ε > (0:ℝ), ∃ p : Fin n → Poly m, ∀ t : Tolerance, ∃ s : Tolerance,
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ microstates τ X (Jung.cutoff X) s N,
      ∃ y ∈ microstates σ Y (Jung.cutoff Y) t N, error p x y < ε

theorem transport (h : Approx τ X σ Y) : OrbitTransport.Transport τ X σ Y := by
  intro r hr
  obtain ⟨p,hp⟩ := h (r/3) (by positivity)
  obtain ⟨C,hC,hl⟩ := estimate p (le_trans (by norm_num) (Jung.cutoff_ge Y))
  refine ⟨(r/3)/C,by positivity,fun t => ?_⟩
  obtain ⟨s,hs⟩ := hp t
  refine ⟨s,?_⟩
  filter_upwards [hs] with N hN
  choose! f hf he using hN
  refine ⟨f,fun x hx => hf x hx,?_⟩
  intro x hx y hy z w hz hw hd
  obtain ⟨a,ha,ea⟩ := rotate p x hz
  obtain ⟨b,hb,eb⟩ := rotate p y hw
  have h₁ := hl a b z w (preserve σ Y (hf x hx) hz).1 (preserve σ Y (hf y hy) hw).1
  rw [ea,eb] at h₁
  refine ⟨a,b,ha,hb,?_⟩
  have hd' := (lt_div_iff₀ hC).mp hd
  linarith only [h₁,he x hx,he y hy,hd']

theorem bounded (h : Approx τ X σ Y) (hb : OrbitRate.Bounded σ Y) : OrbitRate.Bounded τ X :=
  OrbitTransport.bounded τ X σ Y (transport τ X σ Y h) hb

end
end Microstates.OrbitDecoder
