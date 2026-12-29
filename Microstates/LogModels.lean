import Microstates.DeterminantLog
import Microstates.GramMoments
import Microstates.LogTransfer

namespace Microstates.LogModels
open Matrix Unitary Filter MeasureTheory Set Topology
open scoped ComplexOrder
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem powers {A : Matrix ι ι ℂ} (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace.re = ∑ i, (h.eigenvalues i)^n := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.diagonal_pow,Matrix.trace_diagonal,Complex.re_sum, ← Complex.ofReal_pow]


theorem integrable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    [∀ j, DecidableEq (I j)] {L : Filter J} [L.NeBot]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    (hb : 0 < B) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (A : ∀ j, Matrix (I j) (I j) ℂ) (ha : ∀ j, (A j).PosSemidef)
    (hz : ∀ j, ∃ M : Matrix (I j) (I j) ℤ, M.map (Int.castRingHom ℂ) = A j)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hm : ∀ n : ℕ, Tendsto (fun j => w j * ((A j)^n).trace.re) L (𝓝 (∫ x, x^n ∂μ))) :
    Integrable (fun x => Real.log (max x 0)) μ := by
  apply LogTransfer.transfer (L := L) (a := fun j => (ha j).1.eigenvalues)
    _ hb hs hw (fun j i => (ha j).eigenvalues_nonneg i)
  · intro j
    obtain ⟨M,hM⟩ := hz j
    have h := DeterminantLog.entropy M (ha j) hM
    have ht := powers (ha j).1 1
    simp only [pow_one] at ht
    rwa [← ht]
  · intro n
    simpa only [fun j => powers (ha j).1 n] using hm n


open scoped InnerProductSpace

theorem gram {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {m : ℕ} (T : E →L[ℂ] F) (v : Fin m → E)
    {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {L : Filter J} [L.NeBot] (A : ∀ j, Matrix (I j) (I j) ℂ)
    (ha : ∀ j, (A j).PosSemidef)
    (hz : ∀ j, ∃ M : Matrix (I j) (I j) ℤ, M.map (Int.castRingHom ℂ) = A j)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hm : ∀ n : ℕ, Tendsto (fun j => w j * ((A j)^n).trace.re) L
      (𝓝 (∑ i, (⟪v i,(FunctionalCutoff.gram T ^ n) (v i)⟫_ℂ).re))) :
    Integrable (fun x => Real.log (max x 0)) (ColumnCut.measure T v) := by
  obtain ⟨B,hb,hs⟩ := GramMoments.support T v
  apply integrable (L := L) hb hs A ha hz w hw
  intro n
  rw [GramMoments.moment]
  exact hm n

end
end Microstates.LogModels
