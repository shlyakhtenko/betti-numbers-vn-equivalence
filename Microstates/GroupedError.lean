import Microstates.FiniteRotationError

namespace Microstates.GroupedError
open CStarAbsorption Filter RotationEstimate
open scoped ComplexOrder Topology
noncomputable section
variable {A G : Type} {m : ℕ} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A} {S V R : ℝ → G × Fin m → A}
    {t : ℝ}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem identity (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (h0 : ∀ i, S 0 i = 0) (hv : StepIsometry.Adapted W V)
    (hu : ∀ s i, V s i ∈ unitary A) (E : Finset G) (w : G → Fin m → ℂ) (ht : 0 < t)
    (r : G → ℝ) (hd : ∀ s ≥ 0, ∀ i, 1 - ‖τ.positiveMap (V s i)‖^2 = defect (r i.1) s)
    (hl : ∀ i, Tendsto (fun n => J (RotationCauchy.approx (fun s => V s i)
      (fun s => S s i) t n)) atTop (𝓝 (J (R t i)))) :
    ‖J ((∑ g ∈ E, ∑ j, w g j • S t (g,j)) - ∑ g ∈ E, ∑ j, w g j • R t (g,j))‖^2 =
      2 * ∫ s in (0:ℝ)..t, ∑ g ∈ E, (∑ j, ‖w g j‖^2) * defect (r g) s := by
  simpa only [Finset.sum_product,RotationCauchy.sq,Finset.sum_mul] using
    FiniteRotationError.identity τ h h0 hv hu (E ×ˢ Finset.univ)
      (fun p => w p.1 p.2) ht (fun p => r p.1) hd (R := R) hl

end
end Microstates.GroupedError
