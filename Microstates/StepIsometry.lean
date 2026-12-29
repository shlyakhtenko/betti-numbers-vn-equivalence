import Microstates.InverseRotation

/-!
# The free Itô isometry on adapted step sums

Only centered increments and the two-increment covariance with past coefficients
are used. Complex weights may depend on the time and noise index. The two
coefficients of each biprocess need not commute.
-/

namespace Microstates.StepIsometry

open TraceDistance TraceProjection InverseRotation
noncomputable section

variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S U V X Y : ℝ → I → A}
  {u : ℕ → ℝ} {n : ℕ} {t a b : ℝ}

def Adapted (W : ℝ → StarSubalgebra ℂ A) (U : ℝ → I → A) : Prop :=
  ∀ s ≥ 0, ∀ i, U s i ∈ W s

/-- A single biprocess term on the interval from `a` to `b`. -/
def piece (S : ℝ → I → A) (a b : ℝ) (i : I) (z : ℂ) (x y : A) : A :=
  z • (x * (S b i - S a i) * y)

def slice (F : Finset I) (S : ℝ → I → A) (w : ℝ → I → ℂ) (U V : ℝ → I → A)
    (a b : ℝ) : A :=
  ∑ i ∈ F, piece S a b i (w a i) (U a i) (V a i)

def integral (F : Finset I) (S : ℝ → I → A) (w : ℝ → I → ℂ) (U V : ℝ → I → A)
    (u : ℕ → ℝ) (n : ℕ) : A :=
  ∑ k ∈ Finset.range n, slice F S w U V (u k) (u (k+1))

/-- The inner product of two elementary biprocesses. -/
def pairing (τ : A →ₗ[ℂ] ℂ) (x y r s : A) : ℂ :=
  τ (star x * r) * τ (star y * s)

/-- Squared distance between two elementary biprocesses. -/
def tensorError (τ : A →ₗ[ℂ] ℂ) (x y r s : A) : ℝ :=
  ((pairing τ x y x y - pairing τ x y r s) -
    (pairing τ r s x y - pairing τ r s r s)).re

private theorem diagonal {ι : Type*} (F : Finset ι) (x y : ι → A)
    (h : ∀ i j, i ≠ j → τ (star (x i) * y j) = 0) :
    τ (star (∑ i ∈ F, x i) * ∑ j ∈ F, y j) = ∑ i ∈ F, τ (star (x i) * y i) := by
  rw [star_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_eq_single i (fun j _ hji ↦ h i j (Ne.symm hji))
    (fun hi' ↦ (hi' hi).elim)

private theorem real_square (ht : FaithfulTrace τ) (x : A) :
    τ (star x * x) = (square τ x : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← ht.star_eq, star_mul, star_star]

private theorem pairing_self (ht : FaithfulTrace τ) (x y : A) :
    pairing τ x y x y = ((square τ x * square τ y : ℝ) : ℂ) := by
  rw [pairing, real_square ht, real_square ht y, Complex.ofReal_mul]

theorem tensorError_expectation (ht : FaithfulTrace τ) {D : StarSubalgebra ℂ A}
    {E : A → A} (hE : IsExpectation τ D E) {x y : A} (hx : x ∈ unitary A)
    (hy : y ∈ unitary A) :
    tensorError τ x y (E x) (E y) = 1 - square τ (E x) * square τ (E y) := by
  have hl (z : A) : τ (star z * E z) = τ (star (E z) * E z) := by
    have h := orthogonal_left hE z (hE.mem z)
    rw [star_sub, sub_mul, map_sub] at h
    exact sub_eq_zero.mp h
  have hr (z : A) : τ (star (E z) * z) = τ (star (E z) * E z) := by
    have h := orthogonal_right hE z (hE.mem z)
    rw [mul_sub, map_sub] at h
    exact sub_eq_zero.mp h
  have h₁ : pairing τ x y (E x) (E y) = pairing τ (E x) (E y) (E x) (E y) := by
    rw [pairing, hl x, hl y, pairing]
  have h₂ : pairing τ (E x) (E y) x y = pairing τ (E x) (E y) (E x) (E y) := by
    rw [pairing, hr x, hr y, pairing]
  rw [tensorError, h₁, h₂, sub_self, sub_zero, pairing_self ht, pairing_self ht,
    square_unitary ht.one hx, square_unitary ht.one hy, one_mul, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_re]

variable [DecidableEq I]

/-- The past algebra and the increment moments needed for the isometry. -/
structure Increments (τ : A →ₗ[ℂ] ℂ) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A) : Prop where
  mono : Monotone W
  adapted : Adapted W S
  centered : ∀ i, Centered τ W (fun s ↦ S s i)
  covariance : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i j, ∀ d ∈ W a, ∀ e ∈ W a,
    τ (star (S b i - S a i) * d * (S b j - S a j) * e) =
      if i = j then ((b - a : ℝ) : ℂ) * τ d * τ e else 0

theorem piece_covariance (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (ha : 0 ≤ a) (hab : a ≤ b) (i j : I) (z z' : ℂ)
    {x y r s : A} (hx : x ∈ W a) (hy : y ∈ W a) (hr : r ∈ W a) (hs' : s ∈ W a) :
    τ (star (piece S a b i z x y) * piece S a b j z' r s) =
      if i = j then ((b - a : ℝ) : ℂ) * (star z * z' * pairing τ x y r s) else 0 := by
  have h : τ (star (x * (S b i - S a i) * y) * (r * (S b j - S a j) * s)) =
      τ (star (S b i - S a i) * (star x * r) * (S b j - S a j) * (s * star y)) := by
    rw [star_mul, star_mul, mul_assoc (star y), ht.trace (star y)]
    simp only [mul_assoc]
  rw [piece, piece, star_smul, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h,
    hs.covariance a b ha hab i j _ (mul_mem (star_mem hx) hr) _ (mul_mem hs' (star_mem hy)),
    ht.trace s (star y), smul_eq_mul, smul_eq_mul]
  split
  · unfold pairing
    ring
  · simp

variable (F : Finset I) (w w' : ℝ → I → ℂ)

theorem slice_mem (hs : Increments τ W S) (hU : Adapted W U) (hV : Adapted W V)
    (ha : 0 ≤ a) (hab : a ≤ b) : slice F S w U V a b ∈ W b := by
  refine sum_mem fun i _ ↦ ?_
  exact (W b).smul_mem (mul_mem (mul_mem (hs.mono hab (hU a ha i))
    (sub_mem (hs.adapted b (ha.trans hab) i) (hs.mono hab (hs.adapted a ha i))))
    (hs.mono hab (hV a ha i))) (w a i)

theorem slice_centered (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (ha : 0 ≤ a) (hab : a ≤ b)
    {d : A} (hd : d ∈ W a) : τ (d * slice F S w U V a b) = 0 := by
  rw [slice, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [piece, mul_smul_comm, map_smul, ← mul_assoc d, ← mul_assoc d, ht.trace _ (V a i),
    ← mul_assoc, hs.centered i a b ha hab _ (mul_mem (hV a ha i) (mul_mem hd (hU a ha i))),
    smul_zero]

theorem slice_pairing (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    τ (star (slice F S w U V a b) * slice F S w' X Y a b) =
      ((b - a : ℝ) : ℂ) * ∑ i ∈ F, star (w a i) * w' a i *
        pairing τ (U a i) (V a i) (X a i) (Y a i) := by
  unfold slice
  rw [diagonal, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [piece_covariance ht hs ha hab i i _ _ (hU a ha i) (hV a ha i) (hX a ha i)
      (hY a ha i), if_pos rfl]
  · intro i j hij
    rw [piece_covariance ht hs ha hab i j _ _ (hU a ha i) (hV a ha i) (hX a ha j)
      (hY a ha j), if_neg hij]

private theorem slice_orthogonal (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (p : Partition u n t) (k l : ℕ) (h : k < l) :
    τ (star (slice F S w U V (u k) (u (k+1))) * slice F S w' X Y (u l) (u (l+1))) = 0 :=
  slice_centered F w' ht hs hX hY (p.nonneg l) (p.mono (Nat.le_succ l))
    (star_mem (hs.mono (p.mono (show k+1 ≤ l from h))
      (slice_mem F w hs hU hV (p.nonneg k) (p.mono (Nat.le_succ k)))))

/-- Polarized free Itô isometry, with arbitrary complex weights on both sides. -/
theorem integral_pairing (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (p : Partition u n t) :
    τ (star (integral F S w U V u n) * integral F S w' X Y u n) =
      ∑ k ∈ Finset.range n, ((u (k+1) - u k : ℝ) : ℂ) *
        ∑ i ∈ F, star (w (u k) i) * w' (u k) i *
          pairing τ (U (u k) i) (V (u k) i) (X (u k) i) (Y (u k) i) := by
  unfold integral
  rw [diagonal]
  · exact Finset.sum_congr rfl fun k _ ↦
      slice_pairing F w w' ht hs hU hV hX hY (p.nonneg k) (p.mono (Nat.le_succ k))
  · intro k l hkl
    rcases lt_or_gt_of_ne hkl with h | h
    · exact slice_orthogonal F w w' ht hs hU hV hX hY p k l h
    · have hh := congrArg star (slice_orthogonal F w' w ht hs hX hY hU hV p l k h)
      rw [← ht.star_eq, star_mul, star_star, star_zero] at hh
      exact hh

private theorem real_mul (x : ℝ) (z : ℂ) : ((x : ℂ) * z).re = x * z.re := by
  simp [Complex.mul_re]

/-- The trace square of a finite sum of elementary biprocess terms. -/
theorem integral_square (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (p : Partition u n t) :
    square τ (integral F S w U V u n) =
      ∑ k ∈ Finset.range n, (u (k+1) - u k) *
        ∑ i ∈ F, ‖w (u k) i‖ ^ 2 * (square τ (U (u k) i) * square τ (V (u k) i)) := by
  rw [square, integral_pairing F w w ht hs hU hV hU hV p, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_mul, Complex.re_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    real_mul, pairing_self ht, Complex.ofReal_re]

/-- The isometry for differences does not require the coefficients to be projections. -/
theorem integral_sub_square (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (p : Partition u n t) :
    square τ (integral F S w U V u n - integral F S w X Y u n) =
      ∑ k ∈ Finset.range n, (u (k+1) - u k) * ∑ i ∈ F, ‖w (u k) i‖ ^ 2 *
        tensorError τ (U (u k) i) (V (u k) i) (X (u k) i) (Y (u k) i) := by
  rw [square, star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
    integral_pairing F w w ht hs hU hV hU hV p, integral_pairing F w w ht hs hU hV hX hY p,
    integral_pairing F w w ht hs hX hY hU hV p, integral_pairing F w w ht hs hX hY hX hY p,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, ← mul_sub, ← mul_sub, real_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_sub, ← mul_sub, ← mul_sub, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, real_mul]
  rfl

/-- In the projected equation of Lemma 3.4 the two original coefficients are
unitary and the projected coefficients are their conditional expectations. -/
theorem integral_projected_square (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hU : Adapted W U) (hV : Adapted W V) (p : Partition u n t)
    {B : ℝ → StarSubalgebra ℂ A} {E : ℝ → A → A}
    (hin : ∀ s ≥ 0, B s ≤ W s) (hE : ∀ s ≥ 0, IsExpectation τ (B s) (E s))
    (hu : ∀ s ≥ 0, ∀ i, U s i ∈ unitary A) (hv : ∀ s ≥ 0, ∀ i, V s i ∈ unitary A) :
    square τ (integral F S w U V u n -
      integral F S w (fun s i ↦ E s (U s i)) (fun s i ↦ E s (V s i)) u n) =
      ∑ k ∈ Finset.range n, (u (k+1) - u k) * ∑ i ∈ F, ‖w (u k) i‖ ^ 2 *
        (1 - square τ (E (u k) (U (u k) i)) * square τ (E (u k) (V (u k) i))) := by
  have hx : Adapted W (fun s i ↦ E s (U s i)) := fun s ha i ↦
    hin _ ha ((hE _ ha).mem _)
  have hy : Adapted W (fun s i ↦ E s (V s i)) := fun s ha i ↦
    hin _ ha ((hE _ ha).mem _)
  rw [integral_sub_square F w ht hs hU hV hx hy p]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [tensorError_expectation ht (hE _ (p.nonneg k)) (hu _ (p.nonneg k) i)
    (hv _ (p.nonneg k) i)]

end
end Microstates.StepIsometry
