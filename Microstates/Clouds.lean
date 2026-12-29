import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
The finite-size packing argument in Proposition 4.1. The manuscript uses disjoint
ambient open balls with centers in the microstate set. In general metric spaces
this is different from imposing a strict separation inequality on the centers.
-/

namespace Microstates.Clouds
open Metric MeasureTheory

variable {X : Type*} [MetricSpace X] {E F : Set X} {r ε L C c p : ℝ}

/-- Centers in E of disjoint open balls of radius r. -/
def Packs (r : ℝ) (E : Set X) (S : Finset X) : Prop :=
  (S : Set X) ⊆ E ∧ (S : Set X).PairwiseDisjoint (fun x => ball x r)

/-- The packing number of the paper, used only for totally bounded sets at positive radii. -/
noncomputable def number (r : ℝ) (E : Set X) : ℕ :=
  sSup {n | ∃ S : Finset X, Packs r E S ∧ S.card = n}

/-- In a finite cover by r-balls, each packing center can be assigned a distinct
cover center lying inside its ball. -/
theorem bounded_sizes (hE : TotallyBounded E) (hr : 0 < r) :
    BddAbove {n | ∃ S : Finset X, Packs r E S ∧ S.card = n} := by
  obtain ⟨T, hT, hcov⟩ := totallyBounded_iff.mp hE r hr
  letI := hT.fintype
  refine ⟨Fintype.card T, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h : ∀ x : S, ∃ y : T, (y : X) ∈ ball (x : X) r := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (hS.1 x.2))
    exact ⟨⟨y, hy⟩, mem_ball'.mpr (mem_ball.mp hxy)⟩
  choose f hf using h
  rw [← Fintype.card_coe S]
  apply Fintype.card_le_of_injective f
  intro x y hxy
  apply Subtype.ext
  by_contra hne
  exact Set.disjoint_left.mp (hS.2 x.2 y.2 hne) (hf x) (by rw [hxy]; exact hf y)

theorem exists_largest (hE : TotallyBounded E) (hr : 0 < r) :
    ∃ S : Finset X, Packs r E S ∧ S.card = number r E := by
  have h : Packs r E ∅ := by simp [Packs]
  have hb := bounded_sizes hE hr
  exact Nat.sSup_mem (s := {n | ∃ S : Finset X, Packs r E S ∧ S.card = n})
    ⟨0, ∅, h, rfl⟩ hb

theorem card_le_number {S : Finset X} (hE : TotallyBounded E) (hr : 0 < r)
    (hS : Packs r E S) : S.card ≤ number r E :=
  le_csSup (bounded_sizes hE hr) ⟨S, hS, rfl⟩

/-- Otherwise one more disjoint ball can be inserted. -/
theorem covers {S : Finset X} (hE : TotallyBounded E) (hr : 0 < r) (hS : Packs r E S)
    (hmax : S.card = number r E) {y : X} (hy : y ∈ E) :
    ∃ z ∈ S, dist y z < 2 * r := by
  classical
  by_contra! h
  have hn : y ∉ S := fun hmem => by
    have hl := h y hmem
    rw [dist_self] at hl
    linarith
  have hp : Packs r E (insert y S) := by
    rw [Packs, Finset.coe_insert]
    exact ⟨Set.insert_subset hy hS.1, hS.2.insert fun z hz _ =>
      ball_disjoint_ball (by rw [← two_mul]; exact h z hz)⟩
  have hle := card_le_number hE hr hp
  rw [Finset.card_insert_of_notMem hn, hmax] at hle
  exact Nat.not_succ_le_self _ hle

/-- The coarse balls isolate the different clouds. All the fine balls in a cloud
lie inside its coarse ball. -/
theorem combine {S : Finset X} {Y : X → Finset X} {B R m : ℝ}
    (hr : 0 < r) (hscale : r + R ≤ B) (hS : Packs B F S)
    (hY : ∀ x ∈ S, Packs r (E ∩ closedBall x R) (Y x))
    (hsize : ∀ x ∈ S, m ≤ ((Y x).card : ℝ)) :
    ∃ T : Finset X, Packs r E T ∧ m * S.card ≤ (T.card : ℝ) := by
  classical
  have sub : ∀ x ∈ S, ∀ y ∈ Y x, ball y r ⊆ ball x B := by
    intro x hx y hy z hz
    have hyx := mem_closedBall.mp ((hY x hx).1 hy).2
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt
      ((add_lt_add_of_lt_of_le (mem_ball.mp hz) hyx).trans_le hscale))
  have hd : (S : Set X).PairwiseDisjoint Y := by
    intro x hx w hw hne
    refine Finset.disjoint_left.mpr fun {y} hy hy' => ?_
    exact Set.disjoint_left.mp (hS.2 hx hw hne) (sub x hx y hy (mem_ball_self hr))
      (sub w hw y hy' (mem_ball_self hr))
  refine ⟨S.biUnion Y, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
    exact ((hY x hx).1 hy).1
  · intro y hy z hz hne
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨w, hw, hz⟩ := Finset.mem_biUnion.mp hz
    by_cases h : x = w
    · subst w
      exact (hY x hx).2 hy hz hne
    · exact (hS.2 hx hw h).mono (sub x hx y hy) (sub w hw z hz)
  · rw [Finset.card_biUnion hd, Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hsize

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Success within (C+2)ε² of a point of E can be detected within (C+4)ε² of a
packing center. A uniform upper bound on the latter probabilities forces many centers. -/
theorem local_bound {S : Finset X} {Z : Ω → X} (hE : TotallyBounded E)
    (hε : 0 < ε) (hc : 0 < c) (hS : Packs (ε ^ 2) E S)
    (hmax : S.card = number (ε ^ 2) E)
    (hsucc : 1 / 2 ≤ μ.real {ω | ∃ y ∈ E, dist (Z ω) y ≤ (C + 2) * ε ^ 2})
    (hball : ∀ z : X, μ.real {ω | dist (Z ω) z ≤ (C + 4) * ε ^ 2} ≤ (ε / c) ^ p) :
    1 / 2 * (c / ε) ^ p ≤ (S.card : ℝ) := by
  let A (z : X) := {ω | dist (Z ω) z ≤ (C + 4) * ε ^ 2}
  have hle : 1 / 2 ≤ (S.card : ℝ) * (ε / c) ^ p := by
    refine hsucc.trans
      ((measureReal_mono (s₂ := ⋃ z ∈ S, A z) ?_ (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le S A).trans ?_))
    · rintro ω ⟨y, hy, hv⟩
      obtain ⟨z, hz, hd⟩ := covers hE (pow_pos hε 2) hS hmax hy
      exact Set.mem_iUnion₂.mpr ⟨z, hz, (dist_triangle (Z ω) y z).trans (by linarith)⟩
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z _ => hball z
  rw [show c / ε = (ε / c)⁻¹ by rw [inv_div],
    Real.inv_rpow (div_nonneg hε.le hc.le), ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (div_pos hε hc) _)).mpr hle

/-- Finite-size inequality preceding (4.1), with p = d N². Here F is the more
accurate microstate set, E is the target, and Z x is the proposed perturbation
x + ε Qₓ H. The probability estimates are the two analytic inputs. -/
theorem finite_size (hE : TotallyBounded E) (hF : TotallyBounded F)
    (hε : 0 < ε) (hsmall : ε ≤ 1) (hc : 0 < c) (hL : 0 ≤ L) {Z : X → Ω → X}
    (hsucc : ∀ x ∈ F, 1 / 2 ≤ μ.real
      {ω | ∃ y ∈ E ∩ closedBall x (L * ε), dist (Z x ω) y ≤ (C + 2) * ε ^ 2})
    (hball : ∀ x ∈ F, ∀ z : X,
      μ.real {ω | dist (Z x ω) z ≤ (C + 4) * ε ^ 2} ≤ (ε / c) ^ p) :
    1 / 2 * (c / ε) ^ p * number ((2 * L + 2) * ε) F ≤ (number (ε ^ 2) E : ℝ) := by
  have hr := pow_pos hε 2
  have hB : 0 < (2 * L + 2) * ε := mul_pos (by linarith) hε
  obtain ⟨S, hS, hmax⟩ := exists_largest hF hB
  have htot (x : X) : TotallyBounded (E ∩ closedBall x (L * ε)) :=
    hE.subset Set.inter_subset_left
  choose Y hY heq using fun x => exists_largest (htot x) hr
  have hscale : ε ^ 2 + L * ε ≤ (2 * L + 2) * ε := by
    nlinarith [mul_nonneg hL hε.le]
  obtain ⟨T, hT, hcard⟩ := combine hr hscale hS (fun x _ => hY x) fun x hx =>
    local_bound (htot x) hε hc (hY x) (heq x) (hsucc x (hS.1 hx)) (hball x (hS.1 hx))
  rw [← hmax]
  exact hcard.trans (Nat.cast_le.mpr (card_le_number hE hr hT))

/-- Scaling the small-ball estimate for Qₓ H to the proposed perturbation. -/
theorem scaled_small_ball {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : Ω → V} {u : ℝ} (hε : 0 < ε)
    (hb : ∀ z : V, μ.real {ω | ‖Q ω - z‖ ≤ (C + 4) * ε} ≤ u) (x z : V) :
    μ.real {ω | dist (x + ε • Q ω) z ≤ (C + 4) * ε ^ 2} ≤ u := by
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans (hb (ε⁻¹ • (z - x)))
  intro ω hω
  change dist (x + ε • Q ω) z ≤ (C + 4) * ε ^ 2 at hω
  change ‖Q ω - ε⁻¹ • (z - x)‖ ≤ (C + 4) * ε
  apply le_of_mul_le_mul_left _ hε
  rw [← Real.norm_of_nonneg hε.le, ← norm_smul, Real.norm_of_nonneg hε.le,
    smul_sub, smul_inv_smul₀ hε.ne', sub_sub_eq_add_sub, add_comm _ x, ← dist_eq_norm]
  exact hω.trans_eq (by ring)

/-- Normed-space specialization with the two inputs in the form used for Qₓ H.
The exponent p here denotes d N², before taking the ceiling. -/
theorem normed_finite_size {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E F : Set V} (hE : TotallyBounded E) (hF : TotallyBounded F)
    (hε : 0 < ε) (hsmall : ε ≤ 1) (hc : 0 < c) (hL : 0 ≤ L) {Q : V → Ω → V}
    (hsucc : ∀ x ∈ F, 1 / 2 ≤ μ.real
      {ω | ∃ y ∈ E, ‖y - x - ε • Q x ω‖ ≤ (C + 2) * ε ^ 2 ∧ ‖y - x‖ ≤ L * ε})
    (hball : ∀ x ∈ F, ∀ z : V, μ.real {ω | ‖Q x ω - z‖ ≤ (C + 4) * ε} ≤ (ε / c) ^ p) :
    1 / 2 * (c / ε) ^ p * number ((2 * L + 2) * ε) F ≤ (number (ε ^ 2) E : ℝ) := by
  refine finite_size (Z := fun x ω => x + ε • Q x ω) (μ := μ) (C := C)
    hE hF hε hsmall hc hL ?_ (fun x hx => scaled_small_ball hε (hball x hx) x)
  intro x hx
  refine (hsucc x hx).trans (measureReal_mono ?_ (measure_ne_top μ _))
  rintro ω ⟨y, hy, hq, hd⟩
  refine ⟨y, ⟨hy, mem_closedBall.mpr (by rwa [dist_eq_norm])⟩, ?_⟩
  rwa [dist_comm, dist_eq_norm, ← sub_sub]

end Microstates.Clouds
