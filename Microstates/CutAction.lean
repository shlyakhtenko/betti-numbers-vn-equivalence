import Microstates.Isonormal
import Microstates.Displacement

/-! The Gaussian subgraph in coordinates for the regular representation.
At the point ω the diagonal projection at k is the indicator of S k. The
left translate by g has kth entry the indicator of S (g⁻¹ * k). -/

namespace Microstates.CutAction
open MeasureTheory Isonormal
open scoped symmDiff
universe u v

variable {G : Type u} [Group G] {Ω : Type v} [MeasurableSpace Ω]

/-- The measure can be infinite. Every diagonal entry has unit integral. -/
structure Data (G : Type u) [Group G] (Ω : Type v) [MeasurableSpace Ω] where
  μ : Measure Ω
  act : G → Ω → Ω
  act_one : ∀ ω, act 1 ω = ω
  act_mul : ∀ g h ω, act (g * h) ω = act g (act h ω)
  preserves : ∀ g, MeasurePreserving (act g) μ μ
  S : G → Set Ω
  meas : ∀ k, MeasurableSet (S k)
  mass : ∀ k, μ (S k) = 1
  cov : ∀ k g, act g ⁻¹' S k = S (k * g)

variable (a : Data G Ω)

noncomputable def Data.q (g : G) := a.μ.real (a.S g ∩ a.S 1)

theorem Data.finite (g : G) : a.μ (a.S g) ≠ ⊤ := by simp [a.mass]

theorem Data.pair (g k : G) :
    a.μ.real (a.S (g * k) ∩ a.S k) = a.q g := by
  have h := (a.preserves k).measure_preimage ((a.meas g).inter (a.meas 1)).nullMeasurableSet
  rw [Set.preimage_inter, a.cov, a.cov, one_mul] at h
  rw [Data.q, Measure.real, h]
  rfl

theorem Data.inv (g : G) : a.q g⁻¹ = a.q g := by
  rw [← a.pair g⁻¹ g, inv_mul_cancel, Set.inter_comm]
  rfl

theorem Data.diff (g k : G) :
    a.μ.real (a.S (g⁻¹ * k) \ a.S k) = 1 - a.q g := by
  have h := measureReal_inter_add_diff (a.meas k) (a.finite (g⁻¹ * k))
  rw [a.pair, a.inv] at h
  simp only [Measure.real, a.mass, ENNReal.toReal_one] at h ⊢
  linarith

theorem Data.displacement (g : G) :
    a.μ.real (a.S g⁻¹ ∆ a.S 1) / 2 = 1 - a.q g := by
  have h := measureReal_inter_add_diff (a.meas 1) (a.finite g⁻¹)
  have h' := measureReal_inter_add_diff (a.meas g⁻¹) (a.finite 1)
  rw [Set.inter_comm] at h'
  rw [measureReal_symmDiff_eq (a.meas g⁻¹) (a.meas 1) (a.finite _) (a.finite _),
      ← a.inv g, Data.q]
  simp only [Measure.real, a.mass, ENNReal.toReal_one] at h h' ⊢
  linarith

structure Exhaustion (a : Data G Ω) where
  S : ℕ → Set Ω
  meas : ∀ n, MeasurableSet (S n)
  finite : ∀ n, a.μ (S n) ≠ ⊤
  mono : Monotone S
  cover : ∀ ω, ∃ n, ω ∈ S n
  inv : ∀ g n, a.act g ⁻¹' S n = S n

theorem exists_exhaustion {ψ : G → ℝ} (hψ : Displacement.IsTest ψ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (b : Data G Ω), SigmaFinite b.μ ∧ Nonempty (Exhaustion b) ∧
      ∀ g, b.q g ≤ Real.exp (-ψ g) ∧ 1 - b.q g ≤ Real.sqrt (2 * ψ g) := by
  obtain ⟨H,N,I,C,ρ,ξ,h⟩ := hψ
  obtain ⟨ν,hν,hm,hu,hd⟩ := realization H
  let b : Data G ((H → ℝ) × ℝ) := {
    μ := ν.prod volume
    act := fun g => move (ρ g)
    act_one := fun ω => by rw [map_one]; rfl
    act_mul := fun g k ω => by rw [map_mul]; rfl
    preserves := fun g => hm (ρ g)
    S := fun k => cut (ρ k⁻¹ ξ)
    meas := fun _ => cut_measurable _
    mass := fun _ => hu _
    cov := by
      intro k g
      rw [mul_inv_rev, map_mul, map_inv ρ g]
      convert move_cut (ρ g) ((ρ g)⁻¹ (ρ k⁻¹ ξ)) using 2
      simp }
  refine ⟨_, _, b, show SigmaFinite (ν.prod volume) from inferInstance, ?_, ?_⟩
  · refine ⟨fun n => Set.univ ×ˢ Set.Icc (-(n:ℝ)) n,
      fun _ => MeasurableSet.univ.prod measurableSet_Icc, ?_, ?_, ?_, ?_⟩
    · intro n
      change ν.prod volume _ ≠ ⊤
      rw [Measure.prod_prod,measure_univ,one_mul]
      exact measure_Icc_lt_top.ne
    · intro n m h
      exact Set.prod_mono le_rfl (Set.Icc_subset_Icc
        (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h))
    · intro ω
      obtain ⟨n,hn⟩ := exists_nat_gt |ω.2|
      exact ⟨n,Set.mem_univ _,abs_le.mp hn.le⟩
    · intro g n
      rfl
  intro g
  have eq := b.displacement g
  change (ν.prod volume).real (cut (ρ g⁻¹⁻¹ ξ) ∆ cut (ρ (1 : G)⁻¹ ξ)) / 2 = _ at eq
  rw [inv_inv, inv_one, map_one] at eq
  change (ν.prod volume).real (cut (ρ g ξ) ∆ cut ξ) / 2 = _ at eq
  have h₀ := hd (ρ g ξ) ξ
  dsimp only at h₀
  rw [eq] at h₀
  rw [h g]
  exact ⟨by linarith [h₀.1], h₀.2⟩

/-- Every squared displacement test yields a covariant family of cuts.
The overlap controls the coefficient estimate, and its loss controls the trace. -/
theorem exists_cuts {ψ : G → ℝ} (hψ : Displacement.IsTest ψ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (b : Data G Ω), SigmaFinite b.μ ∧
      ∀ g, b.q g ≤ Real.exp (-ψ g) ∧ 1 - b.q g ≤ Real.sqrt (2 * ψ g) := by
  obtain ⟨Ω,m,b,hb,_,h⟩ := exists_exhaustion hψ
  exact ⟨Ω,m,b,hb,h⟩

end Microstates.CutAction
