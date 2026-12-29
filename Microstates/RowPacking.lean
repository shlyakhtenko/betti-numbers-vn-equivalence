import Microstates.RowDimension
import Microstates.PackingReduction

namespace Microstates.RowPacking
open PolynomialAction RowTest PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile
  GaussianPacking UniformLift

variable {n ℓ : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R L C : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

/-- The closed row span supplies the uniform lower subspaces.
The cost identity is at the limiting tuple, with a fixed polynomial test. -/
theorem dimension_le [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
    (hτ : τ 1 = 1) (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (first Z ℓ N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4) (hlikely : Likely τ X S R μ Z)
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      SequentialLift τ X S R Z (fun N x ω => Q ε N x (first Z ℓ N ω)) L C ε i)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Submodule ℝ H) [D.HasOrthogonalProjection] (e : Fin ℓ → H)
    (he : ∀ i, ‖e i‖ = 1)
    {E : Type*} [TopologicalSpace E] {T : E} (V : ℝ → E)
    (hv : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 T))
    {ι : Type*} (F : ι → E → Fin ℓ → H) (hf : ∀ j, Continuous (F j))
    (h : (fun i => D.starProjection (e i)) ∈ closure (Set.range fun j => F j T))
    (U : ι → List (Term n n ℓ)) (hU : ∀ j, ∃ W, represents (U j) W)
    (P : ℝ → List (Term n ℓ n))
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), represents (P ε) (Q ε))
    (hid : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      cost τ X (U j) (P ε) = RowDimension.error e (F j (V ε))) :
    RowDimension.dimension D e ≤ MicrostateProfile.dimension τ X R := by
  apply lower_bound Q hR hne hH hL hC hlikely hlift
  intro d _ hd
  apply RowDimension.lower D e hτ hR he hd (fun j => F j T) h U hU P Q hP
  intro j
  have hc : Continuous (RowDimension.error e) := by unfold RowDimension.error; fun_prop
  exact ((hc.comp (hf j)).continuousAt.tendsto.comp hv).congr' ((hid j).mono fun _ hε => hε.symm)

end Microstates.RowPacking
