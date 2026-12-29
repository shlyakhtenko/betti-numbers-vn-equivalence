import Microstates.QuadraticVariation

/-! Transfer of tensor expressions and Hilbert space errors along a joint matrix model. -/
namespace Microstates.JointTrace
open MatrixTuple PolynomialAction MicrostateProfile AlgebraAction Filter Topology
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ → ℕ} {m n l : ℕ}
    (D : Subalgebra ℂ (A × (∀ k, Mat (M k))))

def paired (a : A) (x : ∀ k, Mat (M k)) : Prop := (a,x) ∈ D

theorem word_mem {X : Fin n → A} {x : ∀ k, Fin n → Mat (M k)}
    (hx : ∀ i, paired D (X i) (fun k => x k i)) (w : List (Fin n)) :
    paired D (word X w) (fun k => word (x k) w) := by
  induction w with
  | nil => exact D.one_mem
  | cons i w ih => exact D.mul_mem (hx i) ih

theorem action_mem {X : Fin n → A} {x : ∀ k, Fin n → Mat (M k)}
    {S : Fin m → A} {s : ∀ k, Fin m → Mat (M k)}
    (hx : ∀ i, paired D (X i) (fun k => x k i))
    (hs : ∀ i, paired D (S i) (fun k => s k i))
    (P : List (Term n m l)) (i : Fin l) :
    paired D (act X P S i) (fun k => act (x k) P (s k) i) := by
  induction P with
  | nil => simp only [act, List.map_nil, List.sum_nil, Pi.zero_apply]; exact D.zero_mem
  | cons p P ih =>
    simp only [cons, Pi.add_apply]
    have h : paired D (single X p S i) (fun k => single (x k) p (s k) i) := by
      by_cases hi : i = p.i
      · simp only [single,if_pos hi]
        exact D.smul_mem (D.mul_mem (D.mul_mem (word_mem D hx p.a) (hs p.j))
          (word_mem D hx p.b)) p.z
      · simp only [single,if_neg hi]
        exact D.zero_mem
    exact D.add_mem h ih

def traceLimit (τ : A →ₗ[ℂ] ℂ) (f : Filter ℕ) : Prop :=
  ∀ a x, paired D a x → Tendsto (fun k => tr (x k)) f (𝓝 (τ a))

theorem norm_limit {τ : A →ₗ[ℂ] ℂ} {f : Filter ℕ} (ht : traceLimit D τ f)
    {Y : Fin n → A} {y : ∀ k, Space n (M k)}
    (hy : ∀ i, paired D (Y i) (fun k => matrix (y k) i)) :
    Tendsto (fun k => ‖y k‖^2) f (𝓝 (∑ i, (τ (Y i ^ 2)).re)) := by
  simp only [MatrixTuple.norm_sq]
  apply tendsto_finsetSum
  intro i _
  apply (Complex.continuous_re.tendsto _).comp
  simp only [sq]
  exact ht _ _ (D.mul_mem (hy i) (hy i))

theorem diff {Y X : Fin n → A} {x y : ∀ k, Space n (M k)}
    (hy : ∀ i, paired D (Y i) (fun k => matrix (y k) i))
    (hx : ∀ i, paired D (X i) (fun k => matrix (x k) i)) (i : Fin n) :
    paired D (Y i - X i) (fun k => matrix (y k - x k) i) :=
  D.sub_mem (hy i) (hx i)

theorem model {X : Fin n → A} {x : ∀ k, Space n (M k)}
    {S : Fin m → A} {s : ∀ k, Space m (M k)}
    (hx : ∀ i, paired D (X i) (fun k => matrix (x k) i))
    (hs : ∀ i, paired D (S i) (fun k => matrix (s k) i))
    {P : List (Term n m n)} {Q : GaussianPacking.Family n m} (hp : RowTest.represents P Q)
    (i : Fin n) :
    paired D (act X P S i) (fun k => matrix (Q (M k) (x k) (s k)) i) := by
  have h := action_mem D (x := fun k => matrix (x k)) (s := fun k => matrix (s k)) hx hs P i
  have e (k : ℕ) : act (matrix (x k)) P (matrix (s k)) = matrix (Q (M k) (x k) (s k)) := by
    rw [← RealPolynomial.matrix_eval]
    exact hp _ _ _
  simpa only [e] using h

section Positive
open scoped ComplexOrder
open TracialAction
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : B →ₚ[ℂ] ℂ} {E : Subalgebra ℂ (B × (∀ k, Mat (M k)))} {f : Filter ℕ}

theorem eventual_bound (ht : traceLimit E φ.toLinearMap f)
    {Y : Fin n → B} {y : ∀ k, Space n (M k)}
    (hy : ∀ i, paired E (Y i) (fun k => matrix (y k) i))
    (ha : ∀ i, IsSelfAdjoint (Y i)) {c b : ℝ} (hc : 0 ≤ c)
    (he : ∀ i, ‖embed φ (Y i)‖ ≤ c) (hb : Real.sqrt n * c < b) :
    ∀ᶠ k in f, ‖y k‖ ≤ b := by
  have hb0 : 0 ≤ b := (show 0 ≤ Real.sqrt n * c by positivity).trans hb.le
  have hlt : (∑ i, (φ.toLinearMap (Y i ^ 2)).re) < b^2 := by
    have hle : (∑ i, (φ.toLinearMap (Y i ^ 2)).re) ≤ ∑ _ : Fin n, c^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (he i) 2
      rw [TracialAction.norm_sq, (ha i).star_eq, ← sq] at h
      exact h
    apply hle.trans_lt
    have h := (sq_lt_sq₀ (by positivity : 0 ≤ Real.sqrt n * c) (by positivity : 0 ≤ b)).mpr hb
    simpa [mul_pow, Real.sq_sqrt] using h
  filter_upwards [(norm_limit E ht hy).eventually (gt_mem_nhds hlt)] with k hk
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ b)).mp hk.le

end Positive

end
end Microstates.JointTrace
