import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Self-adjoint matrix tuples in the microstate metric

The Euclidean coordinates are (Re aᵢⱼ + Im aᵢⱼ)/√N. Hermitian symmetry
recovers both real and imaginary parts from the two transposed positions.
Thus the exact real dimension is n N² and the squared norm is the sum
of the normalized traces of the squares. The construction also covers
size zero, where the coordinate set is empty.
-/

namespace Microstates.MatrixTuple

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- Tuples of n self-adjoint matrices with the normalized Hilbert–Schmidt metric. -/
def Space (n N : ℕ) := Fin n → selfAdjoint (Mat N)

variable {n N : ℕ}

instance : AddCommGroup (Space n N) := inferInstanceAs (AddCommGroup (Fin n → selfAdjoint (Mat N)))
instance : Module ℝ (Space n N) := inferInstanceAs (Module ℝ (Fin n → selfAdjoint (Mat N)))

/-- The i-th matrix, with the usual complex matrix operations. -/
def matrix (x : Space n N) (i : Fin n) : Mat N := (x i).val

theorem hermitian (x : Space n N) (i : Fin n) : (matrix x i).IsHermitian := (x i).property

@[simp] theorem matrix_add (x y : Space n N) (i : Fin n) :
    matrix (x + y) i = matrix x i + matrix y i := rfl

@[simp] theorem matrix_sub (x y : Space n N) (i : Fin n) :
    matrix (x - y) i = matrix x i - matrix y i := rfl

@[simp] theorem matrix_smul (r : ℝ) (x : Space n N) (i : Fin n) :
    matrix (r • x) i = r • matrix x i := rfl

@[simp] theorem matrix_zero (i : Fin n) : matrix (0 : Space n N) i = 0 := rfl

@[ext] theorem ext {x y : Space n N} (h : ∀ i, matrix x i = matrix y i) : x = y :=
  funext fun i => Subtype.ext (h i)

def ofMatrices (a : Fin n → Mat N) (h : ∀ i, (a i).IsHermitian) : Space n N :=
  fun i => ⟨a i, h i⟩

@[simp] theorem matrix_ofMatrices (a : Fin n → Mat N) (h : ∀ i, (a i).IsHermitian)
    (i : Fin n) : matrix (ofMatrices a h) i = a i := rfl

abbrev Index (n N : ℕ) := Fin n × Fin N × Fin N

private def decode (v : EuclideanSpace ℝ (Index n N)) (i : Fin n) : Mat N :=
  Matrix.of fun j k =>
    ⟨(v (i,j,k) + v (i,k,j)) * Real.sqrt N / 2, (v (i,j,k) - v (i,k,j)) * Real.sqrt N / 2⟩

private theorem decode_hermitian (v : EuclideanSpace ℝ (Index n N)) (i : Fin n) :
    (decode v i).IsHermitian := by
  apply Matrix.ext
  intro j k
  simp only [Matrix.conjTranspose_apply, decode, Matrix.of_apply, Complex.star_def]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> ring

/-- A choice of real Euclidean coordinates, including the normalization by √N. -/
def coordinates (n N : ℕ) : Space n N ≃ₗ[ℝ] EuclideanSpace ℝ (Index n N) where
  toFun x := WithLp.toLp 2 fun p =>
    ((matrix x p.1 p.2.1 p.2.2).re + (matrix x p.1 p.2.1 p.2.2).im) / Real.sqrt N
  invFun v := ofMatrices (decode v) (decode_hermitian v)
  left_inv x := by
    apply ext
    intro i
    apply Matrix.ext
    intro j k
    have hn : 0 < N := Nat.zero_lt_of_lt j.isLt
    have hs : Real.sqrt N ≠ 0 := by positivity
    have hk : matrix x i k j = conj (matrix x i j k) := ((hermitian x i).apply k j).symm
    simp only [matrix_ofMatrices, decode, Matrix.of_apply, hk,
      Complex.conj_re, Complex.conj_im]
    apply Complex.ext <;> dsimp <;> field_simp <;> ring
  right_inv v := by
    apply PiLp.ext
    rintro ⟨i,j,k⟩
    have hn : 0 < N := Nat.zero_lt_of_lt j.isLt
    have hs : Real.sqrt N ≠ 0 := by positivity
    simp only [matrix_ofMatrices, decode, Matrix.of_apply]
    field_simp
    ring
  map_add' x y := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_add, Pi.add_apply, matrix_add, Matrix.add_apply,
      Complex.add_re, Complex.add_im]
    ring
  map_smul' r x := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_smul, Pi.smul_apply, matrix_smul, Matrix.smul_apply,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem coordinates_apply (x : Space n N) (i : Fin n) (j k : Fin N) :
    coordinates n N x (i,j,k) = ((matrix x i j k).re + (matrix x i j k).im) / Real.sqrt N := rfl

instance : NormedAddCommGroup (Space n N) :=
  NormedAddCommGroup.induced _ _ (coordinates n N) (coordinates n N).injective

instance : InnerProductSpace ℝ (Space n N) := InnerProductSpace.induced (coordinates n N)

instance : FiniteDimensional ℝ (Space n N) :=
  FiniteDimensional.of_injective (coordinates n N).toLinearMap (coordinates n N).injective

instance : CompleteSpace (Space n N) := FiniteDimensional.complete ℝ _

def euclidean (n N : ℕ) : Space n N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Index n N) :=
  { coordinates n N with norm_map' := fun _ => rfl }

theorem finrank (n N : ℕ) : Module.finrank ℝ (Space n N) = n * N ^ 2 := by
  rw [(coordinates n N).finrank_eq, finrank_euclideanSpace]
  simp [Index, sq]

theorem finrank_le (n N : ℕ) : (Module.finrank ℝ (Space n N) : ℝ) ≤ (n : ℝ) * (N : ℝ) ^ 2 := by
  rw [finrank]
  exact le_of_eq (by push_cast; rfl)

/-- Normalized complex matrix trace. -/
def tr (A : Mat N) : ℂ := Matrix.trace A / N

theorem tr_star_mul (A : Mat N) :
    (tr (Aᴴ * A)).re = (∑ j, ∑ k, ‖A k j‖ ^ 2) / (N : ℝ) := by
  rw [tr, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem sum_entries (A : Mat N) (ha : A.IsHermitian) :
    (∑ j, ∑ k, ((A j k).re + (A j k).im) ^ 2) = ∑ j, ∑ k, ‖A k j‖ ^ 2 := by
  have eq : (∑ j, ∑ k, ((A j k).re + (A j k).im) ^ 2) =
      ∑ j, ∑ k, ((A j k).re - (A j k).im) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hk : A k j = conj (A j k) := (ha.apply k j).symm
    rw [hk, Complex.conj_re, Complex.conj_im, sub_eq_add_neg]
  suffices h : (∑ j, ∑ k, ((A j k).re + (A j k).im) ^ 2) +
      (∑ j, ∑ k, ((A j k).re - (A j k).im) ^ 2) = 2 * ∑ j, ∑ k, ‖A k j‖ ^ 2 by linarith
  rw [Finset.sum_comm (f := fun j k => ‖A k j‖ ^ 2)]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The microstate metric squared, with the unnormalized sum over the n components. -/
theorem norm_sq (x : Space n N) : ‖x‖ ^ 2 = ∑ i, (tr (matrix x i ^ 2)).re := by
  change ‖coordinates n N x‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := tr_star_mul (matrix x i)
  rw [(hermitian x i).eq] at h
  rw [Fintype.sum_prod_type, sq (matrix x i), h]
  simp only [coordinates_apply, Real.norm_eq_abs, sq_abs,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.sum_div]
  rw [sum_entries _ (hermitian x i)]

theorem dist_sq (x y : Space n N) :
    dist x y ^ 2 = ∑ i, (tr ((matrix x i - matrix y i) ^ 2)).re := by
  rw [dist_eq_norm, norm_sq]
  simp only [matrix_sub]

/-- The square norm of each column is bounded by the squared operator norm. -/
theorem column_le (A : Mat N) (j : Fin N) : (∑ k, ‖A k j‖ ^ 2) ≤ ‖A‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (PiLp.single 2 j 1)
  rw [PiLp.norm_single, norm_one, mul_one, PiLp.ofLp_single, Matrix.mulVec_single_one] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [PiLp.norm_sq_eq_of_L2] at hh
  exact hh

theorem tr_star_mul_le (A : Mat N) : (tr (Aᴴ * A)).re ≤ ‖A‖ ^ 2 := by
  rw [tr_star_mul]
  by_cases hn : N = 0
  · subst N
    simp
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr
  calc
    _ ≤ ∑ _ : Fin N, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ => column_le A j
    _ = _ := by simp [mul_comm]

/-- The coordinate-wise operator cutoff implies a common Euclidean radius,
uniform over all matrix sizes. -/
theorem cutoff {R : ℝ} (hR : 0 ≤ R) {x : Space n N} (hx : ∀ i, ‖matrix x i‖ ≤ R) :
    x ∈ Metric.closedBall 0 (Real.sqrt n * R) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ ≤ ∑ _ : Fin n, R ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := tr_star_mul_le (matrix x i)
      rw [(hermitian x i).eq, ← sq] at h
      exact h.trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
    _ = _ := by simp

end

end Microstates.MatrixTuple
