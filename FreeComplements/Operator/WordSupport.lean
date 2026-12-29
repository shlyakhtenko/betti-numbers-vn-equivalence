import FreeComplements.Operator.RowNeumann
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Complementation.Operator.RegularAdjoint
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Concrete word-radius support for finite convolution and Neumann terms

`WordSupported` means the actual Hilbert coefficients vanish outside the
word ball. For a finite-rank free group this is equivalent to finite support
for some radius. The convolution is the literal finite sum of weighted left
translations. Its adjoint has the same propagation bound. The Neumann-series
bounds here cover a single convolution operator; finite matrices and reality
are separate obligations in blueprint G11.
-/

namespace FreeComplements

open Complementation

variable {I : Type*} [DecidableEq I]

def WordSupported (ξ : GroupHilbert (FreeGroup I)) (d : ℕ) : Prop :=
  ∀ g, d < FreeGroup.norm g → ξ g = 0

theorem wordSupported_mono {ξ : GroupHilbert (FreeGroup I)} {d e : ℕ}
    (hξ : WordSupported ξ d) (hde : d ≤ e) : WordSupported ξ e := by
  exact fun g hg => hξ g (lt_of_le_of_lt hde hg)

theorem wordSupported_regular {ξ : GroupHilbert (FreeGroup I)} {r d : ℕ}
    (hξ : WordSupported ξ r) (g : FreeGroup I) (hg : FreeGroup.norm g ≤ d) :
    WordSupported (leftRegularOperator g ξ) (r + d) := by
  intro x hx
  change ξ (g⁻¹ * x) = 0
  have hb : FreeGroup.norm x ≤ FreeGroup.norm g + FreeGroup.norm (g⁻¹ * x) := by
    simpa only [mul_inv_cancel_left] using FreeGroup.norm_mul_le g (g⁻¹ * x)
  exact hξ _ (by omega)

theorem wordSupported_zero (d : ℕ) : WordSupported (0 : GroupHilbert (FreeGroup I)) d := by
  exact fun _ _ => rfl

theorem wordSupported_add {ξ η : GroupHilbert (FreeGroup I)} {d : ℕ}
    (hξ : WordSupported ξ d) (hη : WordSupported η d) : WordSupported (ξ + η) d := by
  intro g hg
  simp only [lp.coeFn_add, Pi.add_apply, hξ g hg, hη g hg, add_zero]

theorem wordSupported_smul {ξ : GroupHilbert (FreeGroup I)} {d : ℕ}
    (hξ : WordSupported ξ d) (c : ℂ) : WordSupported (c • ξ) d := by
  intro g hg
  simp only [lp.coeFn_smul, Pi.smul_apply, hξ g hg, smul_zero]

theorem wordSupported_sum {J : Type*} (s : Finset J)
    (ξ : J → GroupHilbert (FreeGroup I)) {d : ℕ}
    (hξ : ∀ j ∈ s, WordSupported (ξ j) d) : WordSupported (∑ j ∈ s, ξ j) d := by
  intro g hg
  simpa only [lp.coeFn_sum, Finset.sum_apply] using
    (Finset.sum_eq_zero (fun j hj => hξ j hj g hg))

noncomputable def finiteConvolution (p : FreeGroup I →₀ ℂ) :
    GroupHilbert (FreeGroup I) →L[ℂ] GroupHilbert (FreeGroup I) :=
  p.sum (fun g c => c • leftRegularOperator g)

theorem finiteConvolution_wordSupported (p : FreeGroup I →₀ ℂ) {r d : ℕ}
    (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) :
    WordSupported (finiteConvolution p ξ) (r + d) := by
  change WordSupported ((∑ g ∈ p.support, p g • leftRegularOperator g) ξ) (r + d)
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] using
    wordSupported_sum p.support (fun g => p g • leftRegularOperator g ξ)
      (fun g hg => wordSupported_smul (wordSupported_regular hξ g (hp g hg)) (p g))

theorem finiteConvolution_adjoint_wordSupported (p : FreeGroup I →₀ ℂ) {r d : ℕ}
    (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) :
    WordSupported ((finiteConvolution p).adjoint ξ) (r + d) := by
  change WordSupported ((∑ g ∈ p.support, p g • leftRegularOperator g).adjoint ξ) (r + d)
  simp only [map_sum, map_smulₛₗ, leftRegularOperator_adjoint,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact wordSupported_sum p.support _ (fun g hg => wordSupported_smul
    (wordSupported_regular hξ g⁻¹ (by simpa only [FreeGroup.norm_inv_eq] using hp g hg)) _)

theorem finite_wordBall [Finite I] (d : ℕ) :
    {g : FreeGroup I | FreeGroup.norm g ≤ d}.Finite := by
  exact (List.finite_length_le (I × Bool) d).preimage FreeGroup.toWord_injective.injOn

theorem wordSupported_finite [Finite I] {ξ : GroupHilbert (FreeGroup I)} {d : ℕ}
    (hξ : WordSupported ξ d) : (Function.support ξ).Finite := by
  apply (finite_wordBall (I := I) d).subset
  exact fun g hg => le_of_not_gt (fun hgt => hg (hξ g hgt))

theorem exists_wordSupported_of_finite {ξ : GroupHilbert (FreeGroup I)}
    (hξ : (Function.support ξ).Finite) : ∃ d : ℕ, WordSupported ξ d := by
  refine ⟨hξ.toFinset.sup FreeGroup.norm, ?_⟩
  intro g hg
  by_contra hne
  exact (not_lt_of_ge (Finset.le_sup (f := FreeGroup.norm) (hξ.mem_toFinset.mpr hne))) hg

theorem finite_support_iff_wordSupported [Finite I] (ξ : GroupHilbert (FreeGroup I)) :
    (Function.support ξ).Finite ↔ ∃ d : ℕ, WordSupported ξ d := by
  exact ⟨exists_wordSupported_of_finite, fun ⟨_, h⟩ => wordSupported_finite h⟩

theorem wordSupported_sub {ξ η : GroupHilbert (FreeGroup I)} {d : ℕ}
    (hξ : WordSupported ξ d) (hη : WordSupported η d) : WordSupported (ξ - η) d := by
  intro g hg
  simp only [lp.coeFn_sub, Pi.sub_apply, hξ g hg, hη g hg, sub_self]

theorem wordSupported_real_smul {ξ : GroupHilbert (FreeGroup I)} {d : ℕ}
    (hξ : WordSupported ξ d) (c : ℝ) : WordSupported (c • ξ) d := by
  intro g hg
  simp only [lp.coeFn_smul, Pi.smul_apply, hξ g hg, smul_zero]

theorem finiteConvolution_neumannStep_wordSupported (p : FreeGroup I →₀ ℂ) {r d : ℕ}
    (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) (Λ : ℝ) :
    WordSupported (gapNeumannStep
      ((finiteConvolution p).comp (finiteConvolution p).adjoint) Λ ξ) (r + 2 * d) := by
  change WordSupported (ξ - Λ⁻¹ • finiteConvolution p ((finiteConvolution p).adjoint ξ)) _
  apply wordSupported_sub (wordSupported_mono hξ (by omega))
  simpa only [two_mul, Nat.add_assoc] using wordSupported_real_smul
    (finiteConvolution_wordSupported p hp (finiteConvolution_adjoint_wordSupported p hp hξ)) Λ⁻¹

theorem finiteConvolution_neumannPow_wordSupported (p : FreeGroup I →₀ ℂ) {r d : ℕ}
    (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) (Λ : ℝ) (ν : ℕ) :
    WordSupported ((gapNeumannStep
      ((finiteConvolution p).comp (finiteConvolution p).adjoint) Λ ^ ν) ξ)
      (r + 2 * d * ν) := by
  induction ν with
  | zero =>
    simpa only [pow_zero, ContinuousLinearMap.one_apply, Nat.mul_zero, Nat.add_zero] using hξ
  | succ ν ih =>
    simpa only [pow_succ', ContinuousLinearMap.mul_apply, Nat.mul_succ, Nat.add_assoc] using
      finiteConvolution_neumannStep_wordSupported p hp ih Λ

theorem finiteConvolution_rowNeumann_wordSupported (p : FreeGroup I →₀ ℂ) {r d : ℕ}
    (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) (μ : ℝ) (ν : ℕ) :
    WordSupported (rowNeumannTerm (finiteConvolution p) μ ξ ν) (r + d + 2 * d * ν) := by
  have hs := wordSupported_real_smul
    (finiteConvolution_adjoint_wordSupported p hp
      (finiteConvolution_neumannPow_wordSupported p hp hξ
        (gapNeumannScale ((finiteConvolution p).comp (finiteConvolution p).adjoint) μ) ν))
    ((gapNeumannScale ((finiteConvolution p).comp (finiteConvolution p).adjoint) μ)⁻¹)
  simpa only [rowNeumannTerm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

theorem finiteConvolution_projectionNeumann_wordSupported (p : FreeGroup I →₀ ℂ)
    {r d : ℕ} (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) (μ : ℝ) (ν : ℕ) :
    WordSupported (rowNeumannTerm (finiteConvolution p) μ (finiteConvolution p ξ) ν)
      (r + 2 * d + 2 * d * ν) := by
  simpa only [two_mul, Nat.add_assoc] using finiteConvolution_rowNeumann_wordSupported p hp
    (finiteConvolution_wordSupported p hp hξ) μ ν

theorem finiteConvolution_projectionSeries_wordSupported (p : FreeGroup I →₀ ℂ)
    {r d : ℕ} (hp : ∀ g ∈ p.support, FreeGroup.norm g ≤ d)
    {ξ : GroupHilbert (FreeGroup I)} (hξ : WordSupported ξ r) (μ : ℝ) (ν : ℕ) :
    WordSupported (rowProjectionSeriesTerm (finiteConvolution p) μ ξ ν) (r + 2 * d * ν) := by
  cases ν with
  | zero => simpa only [rowProjectionSeriesTerm, Nat.mul_zero, Nat.add_zero] using hξ
  | succ ν =>
    simpa only [rowProjectionSeriesTerm, neg_one_smul, Nat.mul_succ,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using wordSupported_smul
      (finiteConvolution_projectionNeumann_wordSupported p hp hξ μ ν) (-1)

end FreeComplements
