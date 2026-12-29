import Microstates.MatrixTuple
import Microstates.AsymptoticPacking

/-!
# The microstate spaces and packing profile of Proposition 4.1

For a self-adjoint tuple X, adjoints of letters in a monomial add no new
letters. Thus a list of indices suffices to encode a test. The definitions
only need the algebra operations and the moment functional. The matrix
tuples themselves are self-adjoint by construction.

The dimension below is defined by the packing formula at a fixed operator
norm cutoff. Empty packings have normalized logarithm zero. In the lower
bound we require arbitrarily large nonempty matrix sizes at each tolerance.
-/

namespace Microstates.MicrostateProfile

open Filter Topology Metric MeasureTheory MatrixTuple AsymptoticPacking
open scoped Matrix.Norms.L2Operator

noncomputable section

structure Tolerance where
  m : ℕ
  γ : ℝ
  pos : 0 < γ

instance : Nonempty Tolerance := ⟨⟨1, 1, one_pos⟩⟩

variable {n N : ℕ}

/-- Evaluation in the order of the letters, including the empty product. -/
def word {B : Type*} [Monoid B] (x : Fin n → B) (p : List (Fin n)) : B :=
  (p.map x).prod

@[simp] theorem word_nil {B : Type*} [Monoid B] (x : Fin n → B) : word x [] = 1 := rfl

@[simp] theorem word_cons {B : Type*} [Monoid B] (x : Fin n → B) (i : Fin n)
    (p : List (Fin n)) : word x (i :: p) = x i * word x p := rfl

variable {A : Type*} [Semiring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (R : ℝ)

/-- Voiculescu's microstate set at tolerance (m, γ) and matrix size N. -/
def microstates (i : Tolerance) (N : ℕ) : Set (Space n N) :=
  {x | (∀ j, ‖matrix x j‖ ≤ R) ∧
    ∀ p : List (Fin n), 1 ≤ p.length → p.length ≤ i.m →
      ‖tr (word (matrix x) p) - τ (word X p)‖ < i.γ}

theorem mono {i j : Tolerance} (hm : i.m ≤ j.m) (hγ : j.γ ≤ i.γ) :
    microstates τ X R j N ⊆ microstates τ X R i N := by
  intro x hx
  exact ⟨hx.1, fun p h hp => (hx.2 p h (hp.trans hm)).trans_le hγ⟩

/-- Existence of microstates for arbitrarily large sizes at every tolerance. -/
def Approximable : Prop := ∀ i, ∃ᶠ N in atTop, (microstates τ X R i N).Nonempty

/-- Infimum over tolerances of the size limsup of normalized log packing numbers. -/
def profile (a : ℝ) := AsymptoticPacking.profile (microstates τ X R) a

/-- Upper small-radius slope in Jung's packing formula. -/
def dimension : ℝ := limsup (Packing.slope (profile τ X R)) (𝓝[>] (0 : ℝ))

variable {R} (hR : 0 ≤ R)
include hR

theorem cutoff_ball (i : Tolerance) (N : ℕ) :
    microstates τ X R i N ⊆ closedBall 0 (Real.sqrt n * R) :=
  fun _ hx => cutoff hR hx.1

theorem bounded {a : ℝ} (ha : 0 < a) : BoundedAt (microstates τ X R) a :=
  boundedAt _ (by positivity) (cutoff_ball τ X hR) (finrank_le n) ha

theorem profile_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ profile τ X R a :=
  AsymptoticPacking.profile_nonneg _ (bounded τ X hR ha)

theorem profile_le {a : ℝ} (ha : 0 < a) :
    profile τ X R a ≤ n * Real.log ((a + Real.sqrt n * R) / a) :=
  AsymptoticPacking.profile_upper _ (by positivity) (cutoff_ball τ X hR) (finrank_le n) ha

theorem slope_nonneg :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ Packing.slope (profile τ X R) a := by
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  exact div_nonneg (profile_nonneg τ X hR ha) (abs_nonneg _)

theorem dimension_nonneg : 0 ≤ dimension τ X R :=
  le_limsup_of_frequently_le (slope_nonneg τ X hR).frequently
    (slope_bounded _ (by positivity) (cutoff_ball τ X hR) (finrank_le n) (Nat.cast_nonneg _))

/-- The ambient dimension n N² gives the sharp upper bound n at any fixed cutoff. -/
theorem dimension_le : dimension τ X R ≤ n := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between h
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le _ (slope_nonneg τ X hR)) hb'
  have hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hl := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually
    (eventually_gt_atTop (n * Real.log (1 + Real.sqrt n * R) / (b - n)))
  obtain ⟨a, ha, ha₀, ha₁, ha₂⟩ :=
    (hf.and_eventually (eventually_mem_nhdsWithin.and (hs.and hl))).exists
  change 0 < a at ha₀
  have hneg := Real.log_neg ha₀ ha₁
  rw [Packing.slope, abs_of_neg hneg, lt_div_iff₀ (neg_pos.mpr hneg)] at ha
  have hbound := ha.trans_le (profile_le τ X hR ha₀)
  rw [Real.log_div (by positivity) ha₀.ne'] at hbound
  have hmono := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : 0 < a + Real.sqrt n * R)
      (add_le_add_left ha₁.le _)) (Nat.cast_nonneg n)
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hb)).mp ha₂
  simp only [Function.comp_apply] at hlarge
  linarith

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    [∀ N, IsFiniteMeasure (μ N)]

/-- A fixed exponent d follows from the two probability estimates. -/
theorem exponent_le (hne : Approximable τ X R) {L C c d : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CloudEstimates (microstates τ X R) μ L C c d ε) :
    d ≤ dimension τ X R :=
  AsymptoticPacking.dimension_of_clouds _ μ (by positivity) (Nat.cast_nonneg n)
    (cutoff_ball τ X hR) (finrank_le n) hne hL hc h

/-- Pass from every 0 < d < rank to the rank itself, including the zero-rank case.
The cloud constants may depend on d. -/
theorem rank_le (hne : Approximable τ X R) {rank : ℝ}
    (h : ∀ d : ℝ, 0 < d → d < rank →
      ∃ L C c : ℝ, 0 ≤ L ∧ 0 < c ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), CloudEstimates (microstates τ X R) μ L C c d ε) :
    rank ≤ dimension τ X R := by
  by_contra! hlt
  obtain ⟨d, hd, hd'⟩ := exists_between hlt
  obtain ⟨L, C, c, hL, hc, hcloud⟩ := h d ((dimension_nonneg τ X hR).trans_lt hd) hd'
  exact hd.not_ge (exponent_le τ X hR μ hne hL hc hcloud)

end

end Microstates.MicrostateProfile
