import Microstates.MicrostateProfile
import Microstates.SingularDirections

/-!
# Gaussian perturbations of microstate spaces in Proposition 4.1

Uniform lifting concerns the output tolerance and selects an input tolerance.
The singular-value argument imposes a separate input tolerance. Refining these
together, the same perturbations give both estimates for the packing argument.
The Gaussian scale, success probability and dimension exponent are explicit.
-/

namespace Microstates.GaussianPacking

open Filter Topology MeasureTheory ProbabilityTheory MatrixTuple MicrostateProfile Real

noncomputable section

variable {n ℓ N : ℕ}

scoped instance : MeasurableSpace (Space n N) := borel (Space n N)
scoped instance : BorelSpace (Space n N) := ⟨rfl⟩

/-- The real linear maps in the Gaussian variables, for fixed ε. -/
abbrev Family (n ℓ : ℕ) := ∀ N, Space n N → Space ℓ N →L[ℝ] Space n N

variable {A : Type*} [Semiring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)
    (X : Fin n → A) (R : ℝ)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Space ℓ N)

/-- For each requested tolerance, a sufficiently accurate input lifts with
probability at least one half, uniformly over the input at each large size. -/
def Success (Q : Family n ℓ) (L C ε : ℝ) : Prop :=
  ∀ i, ∃ j, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X R j N,
    1 / 2 ≤ (μ N).real {ω | ∃ y ∈ microstates τ X R i N,
      ‖y - x - ε • Q N x (H N ω)‖ ≤ (C + 2) * ε ^ 2 ∧ ‖y - x‖ ≤ L * ε}

/-- The lower norm bound may hold on a different subspace at each input. -/
def LowerSubspaces (Q : Family n ℓ) (d l : ℝ) : Prop :=
  ∃ j, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X R j N,
    ∃ S : Submodule ℝ (Space ℓ N), d * (N : ℝ) ^ 2 ≤ Module.finrank ℝ S ∧
      ∀ u ∈ S, l * ‖u‖ ≤ ‖Q N x u‖

/-- Refine by increasing the number of moments and decreasing their tolerance. -/
theorem common_refinement (i j : Tolerance) :
    ∃ k, ∀ N, microstates τ X R k N ⊆ microstates τ X R i N ∩ microstates τ X R j N := by
  refine ⟨⟨max i.m j.m, min i.γ j.γ, lt_min i.pos j.pos⟩, fun N => Set.subset_inter ?_ ?_⟩
  · exact MicrostateProfile.mono τ X R (le_max_left _ _) (min_le_left _ _)
  · exact MicrostateProfile.mono τ X R (le_max_right _ _) (min_le_right _ _)

variable {τ X R μ H} {L C ε l d rank : ℝ}

/-- Combine the two independently quantified hypotheses at one scale. -/
theorem cloud_estimates {Q : Family n ℓ}
    (hH : ∀ N, HasLaw (H N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hl : 0 < l) (hd : 0 < d) (hC : 0 < C + 4) (hε : 0 < ε)
    (hs : Success τ X R μ H Q L C ε) (hq : LowerSubspaces τ X R Q d l) :
    AsymptoticPacking.CloudEstimates (microstates τ X R) μ L C
      (l * √(d / exp 1) / (C + 4)) d ε := by
  intro i
  obtain ⟨j, hj⟩ := hs i
  obtain ⟨j', hj'⟩ := hq
  obtain ⟨k, hk⟩ := common_refinement τ X R j j'
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hj, hj'] with N hN hsucc hdir
  refine ⟨fun x ω => Q N x (H N ω), fun x hx => hsucc x (hk N hx).1, ?_⟩
  intro x hx z
  obtain ⟨S, hdim, hS⟩ := hdir x (hk N hx).2
  exact SingularDirections.cloud_bound (Q := Q N x) (hH N) hN hl hd hC hε S hdim hS z

/-- It suffices to find suitable approximants separately at each small scale
and each exponent below the rank. Only the constants must be uniform in ε. -/
theorem rank_le_of_exists (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (H N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (h : ∀ d : ℝ, 0 < d → d < rank →
      ∃ L C l : ℝ, 0 ≤ L ∧ 0 < C + 4 ∧ 0 < l ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Q : Family n ℓ,
          Success τ X R μ H Q L C ε ∧ LowerSubspaces τ X R Q d l) :
    rank ≤ dimension τ X R := by
  letI : ∀ N, IsFiniteMeasure (μ N) := fun N => (hH N).isFiniteMeasure
  apply MicrostateProfile.rank_le τ X hR μ hne
  intro d hd hd'
  obtain ⟨L, C, l, hL, hC, hl, hε⟩ := h d hd hd'
  refine ⟨L, C, l * √(d / exp 1) / (C + 4), hL, by positivity, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hε] with ε hpos hQ
  obtain ⟨Q, hs, hq⟩ := hQ
  exact cloud_estimates hH hl hd hC hpos hs hq

/-- In particular, one may choose the approximating polynomial tensors
independently of d. The lower norm threshold may then depend on d. -/
theorem rank_le (Q : ℝ → Family n ℓ) (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (H N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4)
    (hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Success τ X R μ H (Q ε) L C ε)
    (hq : ∀ d : ℝ, 0 < d → d < rank →
      ∃ l : ℝ, 0 < l ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), LowerSubspaces τ X R (Q ε) d l) :
    rank ≤ dimension τ X R := by
  apply rank_le_of_exists hR hne hH
  intro d hd hd'
  obtain ⟨l, hl, hq'⟩ := hq d hd hd'
  refine ⟨L, C, l, hL, hC, hl, ?_⟩
  filter_upwards [hs, hq'] with ε hsε hqε
  exact ⟨Q ε, hsε, hqε⟩

end

end Microstates.GaussianPacking
