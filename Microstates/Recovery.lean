import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The last steps of Lemma 3.4

First apply Gronwall to the primitive of the sum of squared distances. Only continuity
on the nonnegative half-line is needed. Then propagate membership from a symmetric
generating set using the multiplicative identity of Lemma 3.2.
-/

namespace Microstates.Recovery

open Set

/-- The integral inequality of Lemma 3.4 forces the sum of squared distances to vanish.
The proof differentiates only an integral of `D`, never `D` itself. -/
theorem integral_gronwall {K : ℝ} (hK : 0 ≤ K) (D : ℝ → ℝ)
    (hcont : ContinuousOn D (Ici 0)) (hpos : ∀ t ≥ 0, 0 ≤ D t)
    (bound : ∀ t ≥ 0, D t ≤ 2 * K * ∫ s in (0 : ℝ)..t, D s)
    (t : ℝ) (ht : 0 ≤ t) : D t = 0 := by
  let d := fun s : ℝ => D (max s 0)
  have hd : Continuous d :=
    hcont.comp_continuous (continuous_id.max continuous_const) (fun x => mem_Ici.mpr (le_max_right x 0))
  let A := fun x : ℝ => ∫ s in (0 : ℝ)..x, d s
  have hA (x : ℝ) : HasDerivAt A (d x) x :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 x)
      (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt
  have hD (x : ℝ) (hx : 0 ≤ x) : D x ≤ 2 * K * A x := by
    have h : A x = ∫ s in (0 : ℝ)..x, D s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx]
      exact fun s hs => congrArg D (max_eq_left hs.1)
    rw [h]
    exact bound x hx
  have hzero : A t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := A) (f' := d) (K := 2 * K) (a := 0) (b := t)
      (continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt).continuousOn
      (fun x _ => (hA x).hasDerivWithinAt) (by simp [A]) ?_ t ⟨ht, le_rfl⟩
    intro x hx
    rw [Real.norm_eq_abs, show d x = D x from congrArg D (max_eq_left hx.1),
      abs_of_nonneg (hpos x hx.1), Real.norm_eq_abs]
    exact (hD x hx.1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  exact le_antisymm (by simpa [hzero] using hD t ht) (hpos t ht)

section Group

variable {G M : Type*} [Group G] [Monoid M]

/-- For a symmetric generating set, membership of the generators propagates to every
group element by the multiplication identity and invariance of the submonoid. -/
theorem membership_of_generators (F : Finset G)
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hsym : ∀ g ∈ F, g⁻¹ ∈ F)
    (α : G → M → M) (B : Submonoid M) (V : G → M)
    (hα : ∀ g, ∀ x ∈ B, α g x ∈ B)
    (hone : V 1 = 1) (hmul : ∀ g h, V (g * h) = V g * α g (V h))
    (hmem : ∀ g ∈ F, V g ∈ B) (g : G) : V g ∈ B := by
  have hg : g ∈ Subgroup.closure (F : Set G) := by rw [hgen]; exact Subgroup.mem_top _
  refine Subgroup.closure_induction'' (p := fun x _ => V x ∈ B)
    hmem (fun x hx => hmem _ (hsym x hx)) ?_ ?_ hg
  · change V 1 ∈ B
    rw [hone]
    exact B.one_mem
  · intro x y _ _ hx hy
    change V (x * y) ∈ B
    rw [hmul]
    exact B.mul_mem hx (hα x _ hy)

/-- At a fixed time, the aggregate integral bound for the nonnegative errors suffices
to recover all `V g` in the invariant algebra. Use the multiplicative submonoid of
that algebra for `B`, and the squared distances to it for `q`. -/
theorem recover_all (F : Finset G)
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hsym : ∀ g ∈ F, g⁻¹ ∈ F)
    (K : ℝ) (hK : 0 ≤ K) (q : ℝ → G → ℝ)
    (hc : ∀ g ∈ F, ContinuousOn (fun s => q s g) (Ici 0))
    (hn : ∀ s ≥ 0, ∀ g ∈ F, 0 ≤ q s g)
    (bound : ∀ s ≥ 0, ∑ g ∈ F, q s g ≤ 2 * K * ∫ u in (0 : ℝ)..s, ∑ g ∈ F, q u g)
    (t : ℝ) (ht : 0 ≤ t) (α : G → M → M) (B : Submonoid M) (V : G → M)
    (hα : ∀ g, ∀ x ∈ B, α g x ∈ B)
    (hone : V 1 = 1) (hmul : ∀ g h, V (g * h) = V g * α g (V h))
    (hz : ∀ g ∈ F, q t g = 0 → V g ∈ B) (g : G) : V g ∈ B := by
  have hD := integral_gronwall hK (fun s => ∑ x ∈ F, q s x)
    (continuousOn_finsetSum F hc) (fun s hs => Finset.sum_nonneg (hn s hs)) bound t ht
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (hn t ht)).mp hD
  exact membership_of_generators F hgen hsym α B V hα hone hmul
    (fun x hx => hz x hx (zero x hx)) g

end Group

end Microstates.Recovery
