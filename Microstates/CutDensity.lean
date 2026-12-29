import Microstates.CutIntersection
import Microstates.CutEnergy
import Microstates.FieldLimit

/-! Lemma 2.5 for the covariant diagonal realization of the Gaussian cuts.
The common fixed space is defined pointwise. Its projection has measurable
orbits, and the integral of the resulting field has the asserted energy. -/
namespace Microstates.CutDensity
open Complementation MeasureTheory ProjectionIntegral CutNorm CutIntersection FieldLimit MatrixTrace
variable {G F Ω : Type*} [Group G] [Countable G] [Fintype F] [MeasurableSpace Ω]
variable {P : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G)}
  (a : CutAction.Data G Ω) (hp : IsStarProjection P)
attribute [local instance] Microstates.CutIntersection.hasProjection

theorem diag_bound (F : Type*) [Fintype F] : Bound a.μ (diag a F) :=
  ⟨fun _ => DiagonalCut.isStarProjection _ _, diag_memLp a, fun x => (diag_norm a x).le⟩

include hp in
theorem orbits : Orbits (Q P a) := by
  have hP : Orbits (fun _ : Ω => P) := fun _ => stronglyMeasurable_const
  have hd : Orbits (diag a F) := stronglyMeasurable_diag a
  exact hP.intersection hd (fun _ => hp) (diag_bound a F).proj
    (space P a) (mem_space P a)

include hp in
theorem bound : Bound a.μ (Q P a) :=
  (diag_bound a F).of_dominated (CutIntersection.isStarProjection P a)
    (Q_mul_cut P a) (fun x => (orbits a hp x).aestronglyMeasurable)

noncomputable def X := (bound a hp).X

theorem admissible (hm : InAlgebra P) (hr : Kernel.RealEntries P) :
    X a hp ∈ Admissible.matrices P :=
  Density.admissible (bound a hp) (fun g ω => covariance P a ω hp hm g) hp
    (fun ω => Q_mul_P P a ω hp) (fun ω => realEntries P a ω hm hr)

theorem trace : tr (X a hp) = ∫ ω, tr (Q P a ω) ∂a.μ := Density.tr_X (bound a hp)

variable {ψ : G → ℝ} (hψ : ∀ g, 0 ≤ ψ g) (hq : ∀ g, a.q g ≤ Real.exp (-ψ g))

include hψ hq in
theorem exponential :
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (MatrixL2.coeff (X a hp)) g) ≤
      tr (X a hp - X a hp ^ 2) ∧ tr (X a hp - X a hp ^ 2) ≤ tr (P - X a hp) :=
  CutEnergy.exponential (bound a hp) (Q_mul_cut P a) hp (fun ω => Q_mul_P P a ω hp) hψ hq

include hψ hq in
theorem linear :
    (∑' g, ψ g * OneVector.mass (MatrixL2.coeff (X a hp)) g) ≤ tr (P - X a hp) :=
  CutEnergy.linear (bound a hp) (Q_mul_cut P a) hp (fun ω => Q_mul_P P a ω hp) hψ hq

end Microstates.CutDensity
