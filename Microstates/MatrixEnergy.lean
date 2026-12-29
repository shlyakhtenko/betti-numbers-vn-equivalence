import Microstates.Compression
import Microstates.Energy
import Microstates.MatrixL2

/-!
# The matrix energy estimate in Lemma 2.5

The coefficient pairing identifies the Bessel sum with the matrix energy.
The unweighted sum is the trace of A² by Parseval. All series below converge,
even when the overlap vectors have zero norm and the weight is unbounded.
-/

namespace Microstates.MatrixEnergy

open Complementation Blocks MatrixTrace MatrixL2
open scoped InnerProductSpace

variable {F G H : Type*} [Fintype F] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P A : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ]
  PiLp 2 (fun _ : F => GroupHilbert G)}

/-- The operator bound is independent of the coefficient pairing. -/
theorem defect_trace_le (hP : IsStarProjection P) (hA : 0 ≤ A) (hle : A ≤ P) :
    tr (A - A ^ 2) ≤ tr (P - A) := by
  obtain ⟨K, hK, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hP
  exact tr_mono (Compression.sub_sq_le K hA hle)

variable {ψ : G → ℝ} {v : G → H} {x : F × F → H}
  (orth : Pairwise fun g h => ⟪v g, v h⟫_ℂ = 0)
  (overlap : ∀ g, ‖v g‖ ^ 2 ≤ Real.exp (-ψ g))
  (pairing : ∀ g i j, ⟪v g, x (i, j)⟫_ℂ = block A i j (groupDelta (1 : G)) g)
  (hx : ∑ k, ‖x k‖ ^ 2 = tr A)

include pairing in
theorem mass_eq : Energy.mass v x = OneVector.mass (coeff A) := by
  funext g
  rw [Energy.mass, Fintype.sum_prod_type, mass_coeff]
  simp only [pairing]

include orth overlap pairing

/-- Both weighted series have finite sums. -/
theorem summable_energy (hψ : ∀ g, 0 ≤ ψ g) :
    Summable (fun g => (Real.exp (ψ g) - 1) * OneVector.mass (coeff A) g) ∧
    Summable (fun g => ψ g * OneVector.mass (coeff A) g) := by
  have hs := (Energy.matrix_bessel ψ v orth overlap x).1
  rw [mass_eq pairing] at hs
  have he : Summable (fun g => (Real.exp (ψ g) - 1) * OneVector.mass (coeff A) g) := by
    simpa only [sub_mul, one_mul] using hs.sub (hasSum_mass A).summable
  have hpos (g : G) : 0 ≤ OneVector.mass (coeff A) g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨he, .of_nonneg_of_le (fun g => mul_nonneg (hψ g) (hpos g))
    (fun g => mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
      (hpos g)) he⟩

include hx

theorem matrix_bessel :
    (∑' g, Real.exp (ψ g) * OneVector.mass (coeff A) g) ≤ tr A := by
  rw [← mass_eq pairing, ← hx]
  exact (Energy.matrix_bessel ψ v orth overlap x).2

/-- Subtract the total mass from the Bessel estimate. -/
theorem energy_chain (hA : 0 ≤ A) (hψ : ∀ g, 0 ≤ ψ g) :
    (∑' g, ψ g * OneVector.mass (coeff A) g) ≤
      ∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff A) g ∧
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff A) g) ≤ tr (A - A ^ 2) := by
  have h := Energy.exponential_energy ψ v orth overlap x hψ
  rw [mass_eq pairing, hx, (hasSum_mass A).tsum_eq, hA.star_eq, ← sq, ← tr_sub] at h
  exact h

/-- Lemma 2.5 for arbitrary nonnegative ψ with the given overlap and coefficient data. -/
theorem exponential_energy (hP : IsStarProjection P) (hA : 0 ≤ A) (hle : A ≤ P)
    (hψ : ∀ g, 0 ≤ ψ g) :
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff A) g) ≤ tr (A - A ^ 2) ∧
      tr (A - A ^ 2) ≤ tr (P - A) :=
  ⟨(energy_chain orth overlap pairing hx hA hψ).2, defect_trace_le hP hA hle⟩

/-- The linear estimate used for the simultaneous vector test. -/
theorem linear_energy (hP : IsStarProjection P) (hA : 0 ≤ A) (hle : A ≤ P)
    (hψ : ∀ g, 0 ≤ ψ g) :
    (∑' g, ψ g * OneVector.mass (coeff A) g) ≤ tr (P - A) := by
  obtain ⟨h₁, h₂⟩ := energy_chain orth overlap pairing hx hA hψ
  exact h₁.trans (h₂.trans (defect_trace_le hP hA hle))

end Microstates.MatrixEnergy
