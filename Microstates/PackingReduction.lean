import Microstates.SpectralTransfer
import Microstates.UniformLift
import Microstates.GaussianPacking

/-! Reduction of the lower bound in Proposition 4.1 to joint moment
approximation, deterministic lifting and spectral transfer. -/
namespace Microstates.PackingReduction

open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile
  GaussianPacking UniformLift

variable {n ℓ : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R L C rank : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

/-- Use the same first ℓ Gaussian matrices in the linear map and in all joint tests. -/
def first (Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)) (ℓ N : ℕ) (ω : Ω N) :
    Space ℓ N := fun j => Z N ω j.val

theorem lower_bound [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
    (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (first Z ℓ N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4) (hlikely : Likely τ X S R μ Z)
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      SequentialLift τ X S R Z (fun N x ω => Q ε N x (first Z ℓ N ω)) L C ε i)
    (hq : ∀ d : ℝ, 0 < d → d < rank →
      ∃ l : ℝ, 0 < l ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), LowerSubspaces τ X R (Q ε) d l) :
    rank ≤ dimension τ X R := by
  apply GaussianPacking.rank_le Q hR hne hH hL hC _ hq
  filter_upwards [hlift] with ε he
  intro i
  exact UniformLift.uniform τ X S R μ Z _ L C ε i hlikely (he i)

/-- It suffices to transfer normalized Gram moments at each fixed ε.
The norm bound may depend on ε, while the spectral threshold is fixed. -/
theorem of_gram_moments [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
    (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (first Z ℓ N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4) (hlikely : Likely τ X S R μ Z)
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      SequentialLift τ X S R Z (fun N x ω => Q ε N x (first Z ℓ N ω)) L C ε i)
    (hq : ∀ d : ℝ, 0 < d → d < rank → ∃ l : ℝ, 0 < l ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (ν : Measure ℝ) (M : ℝ),
        IsFiniteMeasure ν ∧ SpectralTransfer.GramMoments τ X R (Q ε) ν ∧
        (∀ᵐ t ∂ν, t ∈ Set.Icc 0 (M ^ 2)) ∧
        (∀ᶠ z in SpectralTransfer.accurate τ X R, ‖Q ε z.1 z.2‖ ≤ M) ∧
        d < ν.real (Set.Ioi (l ^ 2))) :
    rank ≤ dimension τ X R := by
  apply lower_bound Q hR hne hH hL hC hlikely hlift
  intro d hd hr
  obtain ⟨l,hl,he⟩ := hq d hd hr
  refine ⟨l,hl,?_⟩
  filter_upwards [he] with ε hε
  obtain ⟨ν,M,hfin,hm,hs,hb,hh⟩ := hε
  exact SpectralTransfer.lower_subspaces hm hs hb hl.le hh

end Microstates.PackingReduction
