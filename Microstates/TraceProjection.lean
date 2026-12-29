import Microstates.TraceDistance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Constructing the trace-preserving conditional expectation

Compactness of the unit ball for trace pairings allows separation in a weak
dual space. A regularized polar factor tests each separating functional on a
contraction in the subalgebra. Faithfulness gives the bimodule identities.
-/

namespace Microstates.TraceProjection
open TraceDistance

noncomputable section
variable {A : Type*} [CStarAlgebra A]

section Order
variable [PartialOrder A] [StarOrderedRing A]

private theorem contractive_iff (x : A) : ‖x‖ ≤ 1 ↔ star x * x ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg x),
    CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg x)]

private theorem regularized (d : A) (ε : ℝ) (he : 0 < ε) :
    ∃ y r b : A, ‖y‖ ≤ 1 ∧ ‖r‖ ≤ 1 ∧ d = y * (star b * b) ∧
      star b * b = star d * y + ε • r := by
  let a := star d * d + (ε ^ 2) • (1 : A)
  have ha : IsStrictlyPositive a := IsStrictlyPositive.nonneg_add (star_mul_self_nonneg d)
    (IsStrictlyPositive.smul (pow_pos he 2) isStrictlyPositive_one)
  let u := ((CFC.isUnit_sqrt_iff a ha.nonneg).mpr ha.isUnit).unit
  have hu : (u : A) * (u : A) = a := CFC.sqrt_mul_sqrt_self a ha.nonneg
  have hp : 0 ≤ (u : A) := CFC.sqrt_nonneg a
  have hi : star (↑u⁻¹ : A) = (↑u⁻¹ : A) := (CFC.inv_nonneg_of_nonneg u hp).star_eq
  let y := d * (↑u⁻¹ : A)
  let r := ε • (↑u⁻¹ : A)
  have hu' : (u : A) = star d * y + ε • r := by
    have h := congrArg (fun v : A ↦ v * (↑u⁻¹ : A)) hu
    change (u : A) * (u : A) * (↑u⁻¹ : A) = a * (↑u⁻¹ : A) at h
    simpa only [a, y, r, mul_assoc, Units.mul_inv, mul_one, add_mul, smul_mul_assoc, one_mul,
      smul_smul, sq] using h
  have hid : star y * y + star r * r = 1 := by
    have h := congrArg (fun v : A ↦ (↑u⁻¹ : A) * v) hu'
    change (↑u⁻¹ : A) * u = (↑u⁻¹ : A) * (star d * y + ε • r) at h
    rw [Units.inv_mul, mul_add, mul_smul_comm] at h
    rw [h]
    simp only [y, r, star_mul, star_smul, star_trivial, hi, mul_assoc, smul_mul_assoc]
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  refine ⟨y, r, b, (contractive_iff _).mpr ?_, (contractive_iff _).mpr ?_, ?_, ?_⟩
  · exact (le_add_of_nonneg_right (star_mul_self_nonneg r)).trans_eq hid
  · exact (le_add_of_nonneg_left (star_mul_self_nonneg y)).trans_eq hid
  · rw [← hb, show y = _ from rfl, mul_assoc, Units.inv_mul, mul_one]
  · rw [← hb, hu']

end Order

private theorem defect {x : A} (hx : ‖x‖ ≤ 1) : ∃ b : A, 1 - star x * x = star b * b := by
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr ((contractive_iff x).mp hx))

/-- The properties of a faithful tracial state used below. -/
structure FaithfulTrace (τ : A →ₗ[ℂ] ℂ) : Prop where
  one : τ 1 = 1
  trace : ∀ x y, τ (x * y) = τ (y * x)
  star_eq : ∀ x, τ (star x) = star (τ x)
  nonneg : ∀ x, 0 ≤ square τ x
  faithful : ∀ x, square τ x = 0 → x = 0

def re (τ : A →ₗ[ℂ] ℂ) := Complex.reCLM.toLinearMap.comp (τ.restrictScalars ℝ)

variable {τ : A →ₗ[ℂ] ℂ} (ht : FaithfulTrace τ)

include ht

theorem re_trace (x y : A) : re τ (x * y) = re τ (y * x) :=
  congrArg Complex.re (ht.trace x y)

theorem re_star (x : A) : re τ (star x) = re τ x := by
  change (τ (star x)).re = (τ x).re
  rw [ht.star_eq]
  rfl

theorem re_nonneg (x : A) : 0 ≤ re τ (star x * x) := ht.nonneg x

theorem re_prod_nonneg (b z : A) : 0 ≤ re τ ((star b * b) * (star z * z)) := by
  have h := re_nonneg ht (z * star b)
  rw [star_mul, star_star] at h
  rw [mul_assoc, re_trace ht (star b), ← mul_assoc, mul_assoc (b * star z)]
  exact h

theorem re_contraction {x : A} (hx : ‖x‖ ≤ 1) : re τ x ≤ 1 := by
  obtain ⟨b, hb⟩ := defect hx
  have h := re_nonneg ht b
  have h' := re_nonneg ht (1 - x)
  have hone : re τ 1 = 1 := by change (τ 1).re = 1; rw [ht.one, Complex.one_re]
  rw [← hb, map_sub, hone] at h
  rw [star_sub, star_one, sub_mul, one_mul, mul_sub, mul_one, map_sub, map_sub, map_sub,
    re_star ht, hone] at h'
  linarith

private theorem support_bound {x d y r b : A} (hx : ‖x‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    {ε : ℝ} (he : 0 < ε) (hd : d = y * (star b * b)) (hb : star b * b = star d * y + ε • r) :
    re τ (star d * x) ≤ re τ (star d * y) + ε := by
  obtain ⟨c, hc⟩ := defect hx
  have h := re_prod_nonneg ht b c
  rw [← hc, mul_sub, mul_one, map_sub] at h
  have h' := re_prod_nonneg ht b (x - y)
  have hstar : star d = star b * b * star y := by rw [hd, star_mul, star_mul, star_star]
  have hm : re τ (star b * b * (star x * y)) = re τ (star d * x) := by
    rw [re_trace ht, mul_assoc, ← hd, ← re_star ht (star x * d), star_mul, star_star]
  rw [star_sub, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub,
    map_sub, map_sub, map_sub, hm, ← mul_assoc (star b * b) (star y),
    ← mul_assoc (star b * b) (star y), ← hstar] at h'
  have hs := congrArg (re τ) hb
  rw [map_add, map_smul, smul_eq_mul] at hs
  linarith [mul_le_mul_of_nonneg_left (re_contraction ht hr) he.le]

omit ht in
private theorem value_smul (D : StarSubalgebra ℂ A) (r : ℝ) (d : D) :
    ((r • d : D) : A) = r • (d : A) :=
  D.subtype.toAlgHom.toLinearMap.map_smul_of_tower r d

/-- The unit ball in the subalgebra has the same support function on trace
pairings with elements of D as the ambient unit ball. -/
theorem approximate (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)] {x : A} (hx : ‖x‖ ≤ 1)
    (d : D) (ε : ℝ) (he : 0 < ε) :
    ∃ y : D, ‖y‖ ≤ 1 ∧ re τ (star (d : A) * x) ≤ re τ (star (d : A) * y.val) + ε := by
  letI := CStarAlgebra.spectralOrder D
  letI := CStarAlgebra.spectralOrderedRing D
  obtain ⟨y, r, b, hy, hr, hd, hb⟩ := regularized d ε he
  refine ⟨y, hy, support_bound ht (b := b.val) hx (r := r.val) hr he (congrArg Subtype.val hd) ?_⟩
  rw [← value_smul D ε r]
  exact congrArg Subtype.val hb

omit ht

/-- The algebraic dual of D, with its topology of pointwise convergence. -/
abbrev Pairings (D : StarSubalgebra ℂ A) := WeakBilin (Module.Dual.eval ℝ D).flip

/-- Record the real parts of all trace pairings, separately for each ambient element. -/
def pair (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) (x : A) : Pairings D :=
  show Module.Dual ℝ D from {
    toFun := fun d ↦ re τ (star d.val * x)
    map_add' := fun d e ↦ by
      change re τ (star (d.val + e.val) * x) = _
      rw [star_add, add_mul, map_add]
    map_smul' := fun r d ↦ by
      rw [value_smul, star_smul, star_trivial, smul_mul_assoc, map_smul]
      rfl }

/-- Restriction of the pairing map to the subalgebra. -/
def pairD (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) : D →ₗ[ℝ] Pairings D where
  toFun d := pair τ D d
  map_add' d e := by
    apply LinearMap.ext
    intro z
    change re τ (star z.val * (d.val + e.val)) = re τ (star z.val * d.val) + re τ (star z.val * e.val)
    rw [mul_add, map_add]
  map_smul' r d := by
    apply LinearMap.ext
    intro z
    change re τ (star z.val * (↑(r • d : D) : A)) = r • re τ (star z.val * d.val)
    rw [value_smul, mul_smul_comm, map_smul]

/-- Compactness of the operator unit ball in the topology of trace pairings with D. -/
def CompactBall (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) : Prop :=
  IsCompact (pairD τ D '' Metric.closedBall 0 1)

variable {D : StarSubalgebra ℂ A}

private theorem separate {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hi : Function.Injective B)
    {S : Set (WeakBilin B)} (hc : IsCompact S) (hv : Convex ℝ S)
    {x : WeakBilin B} (hx : x ∉ S) :
    ∃ (d : V) (t : ℝ), (∀ y ∈ S, WeakBilin.eval B d y < t) ∧
      t < WeakBilin.eval B d x := by
  letI : T2Space (WeakBilin B) := (WeakBilin.isEmbedding hi).t2Space
  obtain ⟨f, t, hs, htx⟩ := @geometric_hahn_banach_closed_point (WeakBilin B) _ _
    (instModuleWeakBilin B) S x (WeakBilin.instIsTopologicalAddGroup B) (WeakBilin.instContinuousSMul B)
    (WeakBilin.locallyConvexSpace (B := B)) hv hc.isClosed hx
  obtain ⟨d, rfl⟩ := LinearMap.dualEmbedding_surjective B f
  exact ⟨d, t, hs, htx⟩

include ht

theorem represent_contraction [IsClosed (D : Set A)] (hc : CompactBall τ D)
    {x : A} (hx : ‖x‖ ≤ 1) : ∃ y : D, ‖y‖ ≤ 1 ∧ ∀ d : D,
      re τ (star d.val * y.val) = re τ (star d.val * x) := by
  let B := (Module.Dual.eval ℝ D).flip
  have hm : pair τ D x ∈ pairD τ D '' Metric.closedBall 0 1 := by
    by_contra hn
    have hcv := (convex_closedBall (0 : D) (1 : ℝ)).linear_image (pairD τ D)
    have hi : Function.Injective B := fun _ _ h ↦ LinearMap.ext fun d ↦ LinearMap.congr_fun h d
    obtain ⟨d, t, hs, htx⟩ := separate B hi hc hcv hn
    change t < re τ (star d.val * x) at htx
    obtain ⟨y, hy, hxy⟩ := approximate ht D hx d _ (sub_pos.mpr htx)
    have hyt := hs _ (Set.mem_image_of_mem (pairD τ D)
      (show y ∈ Metric.closedBall 0 1 from by simpa using hy))
    change re τ (star d.val * y.val) < t at hyt
    linarith
  obtain ⟨y, hy, he⟩ := hm
  refine ⟨y, by simpa using hy, ?_⟩
  intro d
  exact congrArg (fun p ↦ WeakBilin.eval B d p) he

omit ht in
private theorem complex_tests {x y : A}
    (h : ∀ d : D, re τ (star d.val * y) = re τ (star d.val * x)) :
    ∀ d ∈ D, τ (d * y) = τ (d * x) := by
  have h' (d : A) (hd : d ∈ D) : (τ (d * y)).re = (τ (d * x)).re := by
    have ht := h ⟨star d, star_mem hd⟩
    change re τ (star (star d) * y) = re τ (star (star d) * x) at ht
    rw [star_star] at ht
    exact ht
  intro d hd
  apply Complex.ext (h' d hd)
  have hi := h' (Complex.I • d) (D.smul_mem hd _)
  simpa [smul_mul_assoc, Complex.mul_re] using hi

/-- A simultaneous representative for all complex trace pairings, with norm control. -/
theorem representative [IsClosed (D : Set A)] (hc : CompactBall τ D) (x : A) :
    ∃ y ∈ D, ‖y‖ ≤ ‖x‖ ∧ ∀ d ∈ D, τ (d * y) = τ (d * x) := by
  by_cases hx : x = 0
  · exact ⟨0, D.zero_mem, by rw [hx], fun _ _ ↦ by rw [hx]⟩
  have hpos := norm_pos_iff.mpr hx
  have hn : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨y, hy, he⟩ := represent_contraction ht hc hn
  refine ⟨(↑(‖x‖ • y : D) : A), (‖x‖ • y : D).property, ?_, ?_⟩
  · change ‖‖x‖ • y‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos.le]
    exact mul_le_of_le_one_right hpos.le hy
  · apply complex_tests (D := D)
    intro d
    rw [value_smul, mul_smul_comm, map_smul, he, ← map_smul, ← mul_smul_comm,
      smul_inv_smul₀ hpos.ne']

/-- Faithfulness separates elements of D through their trace pairings. -/
theorem ext {x y : A} (hx : x ∈ D) (hy : y ∈ D)
    (h : ∀ d ∈ D, τ (d * x) = τ (d * y)) : x = y := by
  apply sub_eq_zero.mp
  apply ht.faithful
  rw [square, mul_sub, map_sub, h _ (star_mem (sub_mem hx hy)), sub_self, Complex.zero_re]

/-- Construction of the conditional expectation as a contractive complex-linear
map. In particular it fixes every element of the subalgebra. -/
theorem exists_expectation [IsClosed (D : Set A)] (hc : CompactBall τ D) :
    ∃ E : A →ₗ[ℂ] A, IsExpectation τ D E ∧ (∀ x, ‖E x‖ ≤ ‖x‖) ∧ ∀ d ∈ D, E d = d := by
  choose f hf using representative ht hc
  have hm (x : A) := (hf x).1
  have htst (x : A) := (hf x).2.2
  let E : A →ₗ[ℂ] A := {
    toFun := f
    map_add' := by
      intro x y
      apply ext ht (hm _) (add_mem (hm _) (hm _))
      intro d hd
      rw [htst _ d hd, mul_add, mul_add, map_add, map_add, htst _ d hd, htst _ d hd]
    map_smul' := by
      intro c x
      change f (c • x) = c • f x
      apply ext ht (hm _) (D.smul_mem (hm _) c)
      intro d hd
      rw [htst _ d hd, mul_smul_comm, mul_smul_comm, map_smul, map_smul, htst _ d hd] }
  refine ⟨E, ?_, fun x ↦ (hf x).2.1, fun d hd ↦ ext ht (hm _) hd (htst d)⟩
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [one_mul] using htst x 1 D.one_mem
  · intro x
    change f (star x) = star (f x)
    apply ext ht (hm _) (star_mem (hm _))
    intro d hd
    have h := htst x (star d) (star_mem hd)
    rw [ht.trace, ht.trace (star d) x] at h
    have h' := congrArg star h
    rw [← ht.star_eq, ← ht.star_eq, star_mul, star_mul, star_star] at h'
    rw [htst _ d hd, h']
  · intro d hd x
    change f (d * x) = d * f x
    apply ext ht (hm _) (mul_mem hd (hm _))
    intro c hc
    rw [htst _ c hc, ← mul_assoc, ← mul_assoc, htst _ _ (mul_mem hc hd)]
  · intro d hd x
    change f (x * d) = f x * d
    apply ext ht (hm _) (mul_mem (hm _) hd)
    intro c hc
    rw [htst _ c hc, ← mul_assoc, ← mul_assoc, ht.trace (c * x) d, ht.trace (c * f x) d,
      ← mul_assoc, ← mul_assoc, htst _ _ (mul_mem hd hc)]

end
end Microstates.TraceProjection
