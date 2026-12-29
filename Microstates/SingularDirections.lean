import Microstates.SmallBall
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Large singular directions from a subspace estimate

The projection onto the eigenvectors of Q†Q with eigenvalues at least l²
is injective on any subspace on which Q expands norms by at least l.
Choosing as many such eigenvectors as the dimension of the subspace gives
the two orthonormal families for the Gaussian small-ball estimate.
-/

namespace Microstates.SingularDirections

open MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open scoped RealInnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Q : E →L[ℝ] F} {l : ℝ}

/-- Parseval expansion in an orthonormal eigenbasis of Q†Q. -/
theorem expansion [Fintype ι] {b : OrthonormalBasis ι ℝ E} {a : ι → ℝ}
    (heig : ∀ i, adjoint Q (Q (b i)) = a i • b i) (x : E) :
    ∑ i, a i * ⟪b i, x⟫ ^ 2 = ‖Q x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← Q.adjoint_inner_right, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Q.adjoint_inner_right, ← Q.adjoint_inner_left, heig, real_inner_smul_left,
    real_inner_comm (b i) x]
  ring

/-- Retaining the coordinates with eigenvalues at least l² does not lower
the dimension of a subspace with the stated norm bound. -/
theorem rank_le [Fintype ι] {b : OrthonormalBasis ι ℝ E} {a : ι → ℝ}
    (heig : ∀ i, adjoint Q (Q (b i)) = a i • b i)
    (S : Submodule ℝ E) (hl : 0 < l) (hS : ∀ x ∈ S, l * ‖x‖ ≤ ‖Q x‖) :
    Module.finrank ℝ S ≤ Fintype.card {i // l ^ 2 ≤ a i} := by
  let J := {i // l ^ 2 ≤ a i}
  let P : S →ₗ[ℝ] (J → ℝ) :=
    LinearMap.pi fun i => ((innerSL ℝ (b i.val)).toLinearMap).comp S.subtype
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hgood (i : ι) (hi : l ^ 2 ≤ a i) : ⟪b i, (x : E)⟫ = 0 :=
      congrFun hx (⟨i, hi⟩ : J)
    let f (i : ι) := (l ^ 2 - a i) * ⟪b i, (x : E)⟫ ^ 2
    have hf (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ f i := by
      rcases le_total (l ^ 2) (a i) with hi | hi
      · simp [f, hgood i hi]
      exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
    have hsum : ∑ i, f i = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg hf)
      simp only [f, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        b.sum_sq_inner_right, expansion heig]
      rw [← mul_pow, sub_nonpos]
      exact pow_le_pow_left₀ (by positivity) (hS x x.property) 2
    have hz (i : ι) : ⟪b i, (x : E)⟫ = 0 := by
      by_cases hi : l ^ 2 ≤ a i
      · exact hgood i hi
      have he := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hsum i (Finset.mem_univ i)
      exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp he |>.resolve_left
        (sub_pos.mpr (lt_of_not_ge hi)).ne')
    have : (x : E) = 0 := by
      rw [← b.sum_repr (x : E)]
      simp [OrthonormalBasis.repr_apply_apply, hz]
    exact Subtype.ext this
  simpa only [J, Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Turn orthonormal eigenvectors with positive eigenvalues into the left
singular directions by normalizing their images. -/
theorem left_family {e : ι → E} {σ : ι → ℝ} (he : Orthonormal ℝ e)
    (hs : ∀ i, 0 < σ i) (heig : ∀ i, adjoint Q (Q (e i)) = (σ i) ^ 2 • e i) :
    ∃ v : ι → F, Orthonormal ℝ v ∧ (∀ i, Q (e i) = σ i • v i) ∧
      ∀ i, adjoint Q (v i) = σ i • e i := by
  classical
  let v (i : ι) := (σ i)⁻¹ • Q (e i)
  have hQ (i : ι) : Q (e i) = σ i • v i := (smul_inv_smul₀ (hs i).ne' _).symm
  have hadj (i : ι) : adjoint Q (v i) = σ i • e i := by
    unfold v
    rw [map_smul, heig, smul_smul, sq, inv_mul_cancel_left₀ (hs i).ne']
  refine ⟨v, orthonormal_iff_ite.mpr ?_, hQ, hadj⟩
  intro i j
  change ⟪v i, (σ j)⁻¹ • Q (e j)⟫ = _
  rw [real_inner_smul_right, ← Q.adjoint_inner_left, hadj, real_inner_smul_left,
    orthonormal_iff_ite.mp he]
  split
  · next h => subst j; rw [mul_one, inv_mul_cancel₀ (hs i).ne']
  · simp

/-- A lower bound on a subspace supplies at least its dimension many singular
directions. The subspace itself need not be spanned by singular vectors. -/
theorem exists_directions (S : Submodule ℝ E) (hl : 0 < l)
    (hS : ∀ x ∈ S, l * ‖x‖ ≤ ‖Q x‖) :
    ∃ (e : Fin (Module.finrank ℝ S) → E) (v : Fin (Module.finrank ℝ S) → F)
      (σ : Fin (Module.finrank ℝ S) → ℝ), Orthonormal ℝ e ∧ Orthonormal ℝ v ∧
      (∀ i, l ≤ σ i) ∧ (∀ i, Q (e i) = σ i • v i) ∧ ∀ i, adjoint Q (v i) = σ i • e i := by
  have hT := Q.isPositive_adjoint_comp_self.isSymmetric
  let b := hT.eigenvectorBasis rfl
  let a := hT.eigenvalues rfl
  have heig (i : Fin (Module.finrank ℝ E)) : adjoint Q (Q (b i)) = a i • b i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.apply_eigenvectorBasis rfl i
  have hcard := rank_le heig S hl hS
  rw [← Fintype.card_fin (Module.finrank ℝ S)] at hcard
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e (i : Fin (Module.finrank ℝ S)) := b (k i).val
  let σ (i : Fin (Module.finrank ℝ S)) := √(a (k i).val)
  have he : Orthonormal ℝ e := b.orthonormal.comp (fun i => (k i).val)
    (Subtype.val_injective.comp k.injective)
  have ha (i) : 0 ≤ a (k i).val := (sq_nonneg l).trans (k i).property
  have hs (i) : l ≤ σ i := (Real.le_sqrt hl.le (ha i)).mpr (k i).property
  have hq (i) : adjoint Q (Q (e i)) = σ i ^ 2 • e i := by
    unfold σ e
    rw [sq_sqrt (ha i), heig]
  obtain ⟨v, hv, hQ, hadj⟩ := left_family he (fun i => hl.trans_le (hs i)) hq
  exact ⟨e, v, σ, he, hv, hs, hQ, hadj⟩

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {H : Ω → E} {N : ℕ} {d C ε : ℝ}

/-- The actual small-ball estimate with a subspace in place of singular data. -/
theorem cloud_bound (hH : HasLaw H (SmallBall.scaledGaussian E N) μ)
    (hN : 0 < N) (hl : 0 < l) (hd : 0 < d) (hC : 0 < C + 4) (hε : 0 < ε)
    (S : Submodule ℝ E) (hdim : d * (N : ℝ) ^ 2 ≤ Module.finrank ℝ S)
    (hS : ∀ x ∈ S, l * ‖x‖ ≤ ‖Q x‖) (z : F) :
    μ.real {ω | ‖Q (H ω) - z‖ ≤ (C + 4) * ε} ≤
      (ε / (l * √(d / exp 1) / (C + 4))) ^ (d * (N : ℝ) ^ 2) := by
  obtain ⟨e, v, σ, he, hv, hs, _, hadj⟩ := exists_directions S hl hS
  exact SmallBall.cloud_bound hH hN hl hd hC hε (by simpa using hdim) he hv hs hadj z

end Microstates.SingularDirections
