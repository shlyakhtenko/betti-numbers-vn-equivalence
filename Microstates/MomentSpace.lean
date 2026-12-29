import Microstates.HilbertSchmidt
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness of the space of moment sequences with fixed mass on a compact interval. -/
namespace Microstates.MomentSpace
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section

abbrev K (B : ℝ) := Icc (0 : ℝ) B

def moments {B : ℝ} (μ : FiniteMeasure (K B)) (k : ℕ) : ℝ :=
  ∫ t, (t : ℝ)^k ∂(μ : Measure (K B))

theorem continuous_moments (B : ℝ) : Continuous (moments (B := B)) := by
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro μ
  let f : BoundedContinuousFunction (K B) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun t => (t : ℝ)^k, by fun_prop⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id (α := FiniteMeasure (K B)) (x := 𝓝 μ)) f

def possible (B : ℝ) (m : ℕ) : Set (ℕ → ℝ) :=
  moments '' {μ : FiniteMeasure (K B) | μ.mass = m}

theorem closed (B : ℝ) (m : ℕ) : IsClosed (possible B m) :=
  ((isCompact_setOf_finiteMeasure_eq_of_compactSpace (K B) m).image
    (continuous_moments B)).isClosed

theorem empirical {B : ℝ} {m N : ℕ} (hN : 0 < N)
    {ι : Type} [Fintype ι] (hc : Fintype.card ι = m * N^2)
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 B) :
    (fun k : ℕ => (∑ i, a i ^ k) / (N : ℝ)^2) ∈ possible B m := by
  let d : ι → Measure (K B) := fun i => Measure.dirac ⟨a i, ha i⟩
  let μ : FiniteMeasure (K B) :=
    ⟨ENNReal.ofReal ((N : ℝ)^2)⁻¹ • (∑ i, d i), by
      constructor
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
        simp [Measure.finsetSum_apply, d])⟩
  have eq (k : ℕ) : moments μ k = (∑ i, a i ^ k) / (N : ℝ)^2 := by
    unfold moments
    change (∫ t : K B, (t : ℝ)^k ∂(ENNReal.ofReal ((N : ℝ)^2)⁻¹ • (∑ i, d i))) = _
    rw [integral_smul_measure, integral_finsetSum_measure (μ := d) (f := fun t : K B => (t : ℝ)^k)
        (fun i _ => integrable_dirac (enorm_lt_top)),
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← div_eq_inv_mul]
    simp [d]
  refine ⟨μ, ?_, funext eq⟩
  have h := eq 0
  simp [moments, hc, Measure.real, ← FiniteMeasure.ennreal_mass, hN.ne'] at h
  exact_mod_cast h

theorem realize {B : ℝ} {m : ℕ} {v : ℕ → ℝ} (hv : v ∈ possible B m) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, t ∈ Icc 0 B) ∧
      ∀ k : ℕ, (∫ t, t^k ∂μ) = v k := by
  obtain ⟨ν, _, rfl⟩ := hv
  refine ⟨(ν : Measure (K B)).map Subtype.val, inferInstance, ?_, ?_⟩
  · exact ae_map_iff (by fun_prop) measurableSet_Icc |>.mpr
      (Eventually.of_forall fun t => t.property)
  · intro k
    rw [integral_map (by fun_prop) (by fun_prop)]
    rfl

open ComplexTrace MatrixTuple MicrostateProfile PolynomialAction GramAction HilbertSchmidt
  SpectralTransfer RankStability ContinuousLinearMap

variable {A : Type*} [Semiring A] [Algebra ℂ A] {n m : ℕ}
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {R : ℝ}

def sequence (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (P : List (Term n m n)) : ℕ → ℝ
  | 0 => m
  | k+1 => (value τ X (powers (gram P) k)).re

theorem polynomial_limit (hτ : τ 1 = 1) (P : List (Term n m n))
    (Q : GaussianPacking.Family n m)
    (h : ∀ N x u, evaluate P (matrix x) (incl u) = incl (Q N x u)) :
    Tendsto (fun z => fun k => gramMoment (Q z.1 z.2) k / (z.1 : ℝ)^2)
      (accurate τ X R) (𝓝 (sequence τ X P)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  cases k with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [(size_tendsto τ X R).eventually (eventually_gt_atTop 0)] with z hz
    have hn : (z.1 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < z.1 from hz).ne'
    simp [sequence, gramMoment, LinearMap.trace_one, MatrixTuple.finrank, hn]
  | succ k =>
    exact real_trace_tendsto τ X R hτ (powers (gram P) k)
      (fun N x => ((adjoint (Q N x)).comp (Q N x)).toLinearMap ^ (k+1))
      (fun N x => extends_power (gram P) (matrix x)
        ((adjoint (Q N x)).comp (Q N x)).toLinearMap
        (gram_eval P (matrix x) (Q N x) (h N x)) k)

theorem spectral_measure (hτ : τ 1 = 1) (hR : 0 ≤ R) (hne : Approximable τ X R)
    (P : List (Term n m n)) (Q : GaussianPacking.Family n m)
    (h : ∀ N x u, evaluate P (matrix x) (incl u) = incl (Q N x u)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ᵐ t ∂μ, t ∈ Icc 0 (bound R P ^ 2)) ∧
      (∀ k : ℕ, (∫ t, t^k ∂μ) = sequence τ X P k) ∧
      GramMoments τ X R Q μ ∧
      (∀ᶠ z in accurate τ X R, ‖Q z.1 z.2‖ ≤ bound R P) := by
  haveI := accurate_neBot τ X R hne
  have hb : ∀ᶠ z in accurate τ X R, ‖Q z.1 z.2‖ ≤ bound R P :=
    (SpectralTransfer.cutoff τ X R).mono fun z hz => op_bound hR hz P _ (h z.1 z.2)
  have hv : sequence τ X P ∈ possible (bound R P ^ 2) m := by
    apply (closed _ _).mem_of_tendsto (polynomial_limit (X := X) (R := R) hτ P Q h)
    filter_upwards [hb, (size_tendsto τ X R).eventually (eventually_gt_atTop 0)] with z hz hn
    simp only [gramMoment_eq_sum]
    exact empirical (show 0 < z.1 from hn) (by rw [Fintype.card_fin, MatrixTuple.finrank])
      (singularSq (Q z.1 z.2)) (singularSq_mem _ hz)
  obtain ⟨μ,hfin,hs,hm⟩ := realize hv
  exact ⟨μ,hfin,hs,hm,gramMoments_of_polynomial τ X R hτ P Q μ h (hm 0)
    (fun k => hm (k+1)),hb⟩

end
end Microstates.MomentSpace
