import Microstates.MicrostateProfile
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Set.Finite.List

/-!
# Uniform lifting from joint microstates in Proposition 4.1

At each matrix size the sample determines a countable sequence of matrix
variables. High probability of joint microstate membership is required only
for each fixed finite prefix and tolerance. The deterministic input needs a
successful lift at just one index along each sequence with improving joint
moments. The contradiction uses monotonicity of outer measure, so no
measurability of the event defined by the existence of a lift is required.
-/

namespace Microstates.UniformLift

open Filter Topology MeasureTheory MatrixTuple MicrostateProfile
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {n N : ℕ}

/-- Adjoin the first r auxiliary variables. -/
def joint {B : Type*} (X : Fin n → B) (S : ℕ → B) (r : ℕ) : Fin (n + r) → B :=
  Fin.append X (fun j : Fin r => S j.val)

theorem joint_prefix {B : Type*} (X : Fin n → B) (S : ℕ → B) {l r : ℕ} (h : l ≤ r) :
    joint X S r ∘ Fin.castLE (Nat.add_le_add_left h n) = joint X S l :=
  Fin.take_append_right l h X (fun j : Fin r => S j.val)

/-- The self-adjoint tuple on which we test joint moments. -/
def combine (x : Space n N) (H : ℕ → selfAdjoint (Mat N)) (r : ℕ) : Space (n + r) N :=
  joint (fun i : Fin n => x i) H r

theorem matrix_combine (x : Space n N) (H : ℕ → selfAdjoint (Mat N)) (r : ℕ) :
    matrix (combine x H r) = joint (matrix x) (fun k => (H k).val) r := by
  funext i
  cases i using Fin.addCases <;> simp [matrix, combine, joint]

variable {A : Type*} [Semiring A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ)
    (X : Fin n → A) (S : ℕ → A) (R : ℝ)

def Joint (i : Tolerance) (r : ℕ) (x : Space n N) (H : ℕ → selfAdjoint (Mat N)) : Prop :=
  combine x H r ∈ microstates τ (joint X S r) R i N

/-- Both a shorter prefix and a weaker moment tolerance are allowed. -/
theorem joint_mono {l r : ℕ} {i j : Tolerance} {x : Space n N} {H : ℕ → selfAdjoint (Mat N)}
    (hr : l ≤ r) (hm : i.m ≤ j.m) (hg : j.γ ≤ i.γ)
    (h : Joint τ X S R j r x H) : Joint τ X S R i l x H := by
  have hx : matrix (combine x H r) ∘ Fin.castLE (Nat.add_le_add_left hr n) =
      matrix (combine x H l) := by
    rw [matrix_combine, matrix_combine, joint_prefix _ _ hr]
  constructor
  · intro a
    rw [← hx]
    exact h.1 _
  intro p h₁ h₂
  have hp := h.2 (p.map (Fin.castLE (Nat.add_le_add_left hr n))) (by simpa)
    (by simpa using h₂.trans hm)
  simp only [word, List.map_map, hx, joint_prefix X S hr] at hp
  exact hp.trans_le hg

def accuracy (k : ℕ) : Tolerance := ⟨k + 1, 1 / ((k : ℝ) + 1), by positivity⟩

theorem eventually_fine (i : Tolerance) :
    ∀ᶠ k in atTop, i.m ≤ (accuracy k).m ∧ (accuracy k).γ ≤ i.γ := by
  filter_upwards [eventually_ge_atTop i.m,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds i.pos)] with k hk hk'
  exact ⟨hk.trans (Nat.le_succ k), hk'⟩

/-- A diagonal sequence of tests suffices for every fixed prefix and tolerance. -/
def Improves (N : ℕ → ℕ) (x : ∀ k, Space n (N k))
    (H : ∀ k, ℕ → selfAdjoint (Mat (N k))) : Prop :=
  ∀ r i, ∀ᶠ k in atTop, Joint τ X S R i r (x k) (H k)

section Sequence

variable {τ X S R} {M : ℕ → ℕ} {x : ∀ k, Space n (M k)}
    {H : ∀ k, ℕ → selfAdjoint (Mat (M k))}

theorem improves_of_diagonal
    (h : ∀ k, Joint τ X S R (accuracy k) k (x k) (H k)) :
    Improves τ X S R M x H := by
  intro r i
  filter_upwards [eventually_ge_atTop r, eventually_fine i] with k hk hi
  exact joint_mono τ X S R hk hi.1 hi.2 (h k)

theorem Improves.moments (h : Improves τ X S R M x H)
    (r : ℕ) (p : List (Fin (n + r))) (hp : 1 ≤ p.length) :
    Tendsto (fun k => tr (word (matrix (combine (x k) (H k) r)) p))
      atTop (𝓝 (τ (word (joint X S r) p))) := by
  refine Metric.tendsto_nhds.mpr fun γ hγ => ?_
  filter_upwards [h r ⟨p.length, γ, hγ⟩] with k hk
  rw [dist_eq_norm]
  exact hk.2 p hp le_rfl

theorem Improves.cutoff (h : Improves τ X S R M x H) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ i, ‖matrix (combine (x k) (H k) r) i‖ ≤ R :=
  (h r (accuracy 0)).mono fun _ hk => hk.1

/-- Every coordinate, even one introduced late in the sequence, represents
a bounded sequence of matrices. -/
theorem Improves.bounded (h : Improves τ X S R M x H) (r : ℕ) (i : Fin (n + r)) :
    ∃ C : ℝ, ∀ k, ‖matrix (combine (x k) (H k) r) i‖ ≤ C := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h.cutoff r)
  refine ⟨max R (∑ k ∈ Finset.range k₀, ‖matrix (combine (x k) (H k) r) i‖), fun k => ?_⟩
  rcases le_or_gt k₀ k with hk | hk
  · exact le_max_of_le_left (hk₀ k hk i)
  exact le_max_of_le_right (Finset.single_le_sum
    (f := fun k => ‖matrix (combine (x k) (H k) r) i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr hk))

end Sequence

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N))
    (Q : ∀ N, Space n N → Ω N → Space n N) (L C ε : ℝ)

/-- The high-probability input supplied by asymptotic freeness and norm control. -/
def Likely : Prop :=
  ∀ (r : ℕ) (u : Tolerance), ∃ j : Tolerance, ∀ᶠ N in atTop,
    ∀ x ∈ microstates τ X R j N,
      1 / 2 < (μ N).real {ω | Joint τ X S R u r x (Z N ω)}

/-- The success event in the first inequality of the cloud estimates. -/
def success (i : Tolerance) (N : ℕ) (x : Space n N) : Set (Ω N) :=
  {ω | ∃ y ∈ microstates τ X R i N,
    ‖y - x - ε • Q N x ω‖ ≤ (C + 2) * ε ^ 2 ∧ ‖y - x‖ ≤ L * ε}

/-- The deterministic lifting input. No probability appears in this condition. -/
def SequentialLift (i : Tolerance) : Prop :=
  ∀ (M : ℕ → ℕ), Tendsto M atTop atTop →
    ∀ (x : ∀ k, Space n (M k)) (ω : ∀ k, Ω (M k)),
      Improves τ X S R M x (fun k => Z (M k) (ω k)) →
      ∃ k, ω k ∈ success τ X R Q L C ε i (M k) (x k)

/-- Convergence of the moments gives eventual membership at each tolerance,
also along a free ultrafilter. The cutoff is required only eventually. -/
theorem eventually_microstates (i : Tolerance) {M : ℕ → ℕ}
    (y : ∀ k, Space n (M k)) {f : Filter ℕ}
    (hcut : ∀ᶠ k in f, ∀ j, ‖matrix (y k) j‖ ≤ R)
    (hmom : ∀ p : List (Fin n), 1 ≤ p.length →
      Tendsto (fun k => tr (word (matrix (y k)) p)) f (𝓝 (τ (word X p)))) :
    ∀ᶠ k in f, y k ∈ microstates τ X R i (M k) := by
  have h : ∀ᶠ k in f, ∀ p ∈ {p : List (Fin n) | p.length ≤ i.m}, 1 ≤ p.length →
      ‖tr (word (matrix (y k)) p) - τ (word X p)‖ < i.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) i.m)).2 fun p _ => ?_
    by_cases hp : 1 ≤ p.length
    · filter_upwards [Metric.tendsto_nhds.mp (hmom p hp) i.γ i.pos] with k hk
      rw [dist_eq_norm] at hk
      exact fun _ => hk
    exact Eventually.of_forall fun _ ht => (hp ht).elim
  filter_upwards [hcut, h] with k hk hk'
  exact ⟨hk, fun p hp hd => hk' p hd hp⟩

omit [∀ N, MeasurableSpace (Ω N)] in
/-- The last step of the deterministic lifting argument. A lift along
any nontrivial filter with strict bounds in the limit succeeds at some index. -/
theorem success_of_limit (i : Tolerance) {M : ℕ → ℕ}
    (x y : ∀ k, Space n (M k)) (ω : ∀ k, Ω (M k)) {f : Filter ℕ} [f.NeBot]
    (hcut : ∀ᶠ k in f, ∀ j, ‖matrix (y k) j‖ ≤ R)
    (hmom : ∀ p : List (Fin n), 1 ≤ p.length →
      Tendsto (fun k => tr (word (matrix (y k)) p)) f (𝓝 (τ (word X p))))
    {a b : ℝ}
    (ha : Tendsto (fun k => ‖y k - x k - ε • Q (M k) (x k) (ω k)‖) f (𝓝 a))
    (hb : Tendsto (fun k => ‖y k - x k‖) f (𝓝 b))
    (ha' : a < (C + 2) * ε ^ 2) (hb' : b < L * ε) :
    ∃ k, ω k ∈ success τ X R Q L C ε i (M k) (x k) := by
  apply Eventually.exists (f := f)
  filter_upwards [eventually_microstates τ X R i y hcut hmom,
    ha.eventually (ge_mem_nhds ha'), hb.eventually (ge_mem_nhds hb')] with k hy h₁ h₂
  exact ⟨y k, hy, h₁, h₂⟩

variable [∀ N, IsFiniteMeasure (μ N)]

/-- The output tolerance and perturbation are fixed. One input tolerance
works for all sufficiently large matrix sizes and all input tuples. -/
theorem uniform (i : Tolerance) (hlikely : Likely τ X S R μ Z)
    (hlift : SequentialLift τ X S R Z Q L C ε i) :
    ∃ j : Tolerance, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X R j N,
      1 / 2 ≤ (μ N).real {ω | ∃ y ∈ microstates τ X R i N,
        ‖y - x - ε • Q N x ω‖ ≤ (C + 2) * ε ^ 2 ∧ ‖y - x‖ ≤ L * ε} := by
  classical
  by_contra h
  have bad (j : Tolerance) : ∃ᶠ N in atTop, ∃ x ∈ microstates τ X R j N,
      (μ N).real (success τ X R Q L C ε i N x) < 1 / 2 := by
    intro he
    apply h
    refine ⟨j, he.mono ?_⟩
    intro N hN x hx
    exact le_of_not_gt fun hlt => hN ⟨x, hx, hlt⟩
  have pick (k : ℕ) : ∃ N ≥ k, ∃ (x : Space n N) (ω : Ω N),
      Joint τ X S R (accuracy k) k x (Z N ω) ∧
      ω ∉ success τ X R Q L C ε i N x := by
    obtain ⟨j, hj⟩ := hlikely k (accuracy k)
    obtain ⟨N, ⟨x, hx, hfail⟩, hN, hjN⟩ :=
      ((bad j).and_eventually ((eventually_ge_atTop k).and hj)).exists
    refine ⟨N, hN, x, ?_⟩
    by_contra hnone
    have sub : {ω | Joint τ X S R (accuracy k) k x (Z N ω)} ⊆
        success τ X R Q L C ε i N x := by
      intro ω hω
      exact Classical.byContradiction fun hn => hnone ⟨ω, hω, hn⟩
    exact (hjN x hx).not_ge ((measureReal_mono sub).trans hfail.le)
  choose M hM using pick
  choose x ω hx using fun k => (hM k).2
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono (fun k => (hM k).1) tendsto_id
  obtain ⟨k, hk⟩ := hlift M ht x ω (improves_of_diagonal fun k => (hx k).1)
  exact (hx k).2 hk

/-- Combine the two bounds even when they are established at different
input tolerances. -/
theorem clouds {c d : ℝ} (hlikely : Likely τ X S R μ Z)
    (hlift : ∀ i, SequentialLift τ X S R Z Q L C ε i)
    (hball : ∃ j : Tolerance, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X R j N,
      ∀ z : Space n N, (μ N).real {ω | ‖Q N x ω - z‖ ≤ (C + 4) * ε} ≤
        (ε / c) ^ (d * (N : ℝ) ^ 2)) :
    AsymptoticPacking.CloudEstimates (microstates τ X R) μ L C c d ε := by
  intro i
  obtain ⟨u, hu⟩ := uniform τ X S R μ Z Q L C ε i hlikely (hlift i)
  obtain ⟨v, hv⟩ := hball
  let j : Tolerance := ⟨max u.m v.m, min u.γ v.γ, lt_min u.pos v.pos⟩
  refine ⟨j, ?_⟩
  filter_upwards [hu, hv] with N huN hvN
  refine ⟨Q N, fun x hx => huN x ?_, fun x hx => hvN x ?_⟩
  · exact MicrostateProfile.mono τ X R (i := u) (j := j) (le_max_left _ _) (min_le_left _ _) hx
  · exact MicrostateProfile.mono τ X R (i := v) (j := j) (le_max_right _ _) (min_le_right _ _) hx

end

end Microstates.UniformLift
