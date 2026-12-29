import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Positive separation for the one-vector reduction in Lemma 2.4

The target is an ordered real vector space, for instance the self-adjoint part of a C*-algebra.
The source topology in `simultaneous_le` can be the weak topology. Only the order epigraph
must be closed. In particular there is no continuity requirement on the nonlinear map itself.
-/

namespace Microstates.Separation

variable {B : Type*} [AddCommGroup B] [Module ℝ B] [PartialOrder B] [IsOrderedAddMonoid B]
  [TopologicalSpace B]

/-- A separating functional bounded below on a nonempty upper set is positive. -/
theorem nonneg_of_boundedBelow_on_upperSet {U : Set B} (hn : U.Nonempty) (hu : IsUpperSet U)
    (φ : StrongDual ℝ B) {a : ℝ} (ha : ∀ y ∈ U, a < φ y) :
    ∀ z : B, 0 ≤ z → 0 ≤ φ z := by
  obtain ⟨y, hy⟩ := hn
  intro z hz
  by_contra! h
  obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr h) (φ y - a)
  have h' := ha (y + n • z) (hu (le_add_of_nonneg_right (nsmul_nonneg hz n)) hy)
  rw [map_add, map_nsmul] at h'
  rw [smul_neg] at hn
  linarith

variable {E : Type*} [TopologicalSpace E]

omit [AddCommGroup B] [Module ℝ B] [IsOrderedAddMonoid B] in

/-- The upper image of a compactly parametrized closed epigraph is closed. -/
theorem closed_upper_image {C : Set E} (hc : IsCompact C) {f : E → B}
    (hcl : IsClosed {p : E × B | p.1 ∈ C ∧ f p.1 ≤ p.2}) :
    IsClosed {y | ∃ x ∈ C, f x ≤ y} := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let j : C × B → E × B := fun p ↦ (p.1.val, p.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have h := isClosedMap_snd_of_compactSpace _ (hcl.preimage hj)
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨(⟨x, hx⟩, y), ⟨hx, hxy⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨x.val, x.property, hxy.2⟩

variable [IsTopologicalAddGroup B] [ContinuousSMul ℝ B] [LocallyConvexSpace ℝ B]
  [PosSMulMono ℝ B] [AddCommGroup E] [Module ℝ E]

/-- Abstract positive-dual reduction of Lemma 2.4. The candidate `x` may depend on the
functional in the hypothesis. One candidate works for the entire order in the conclusion. -/
theorem simultaneous_le {C : Set E} (hc : IsCompact C) {f : E → B}
    (hf : ConvexOn ℝ C f) (hcl : IsClosed {p : E × B | p.1 ∈ C ∧ f p.1 ≤ p.2})
    (b : B) (ht : ∀ φ : StrongDual ℝ B, (∀ z : B, 0 ≤ z → 0 ≤ φ z) →
      ∃ x ∈ C, φ (f x) ≤ φ b) :
    ∃ x ∈ C, f x ≤ b := by
  let U := {y | ∃ x ∈ C, f x ≤ y}
  have hu : IsUpperSet U := by
    rintro y z hyz ⟨x, hx, hxy⟩
    exact ⟨x, hx, hxy.trans hyz⟩
  have hn : U.Nonempty := by
    obtain ⟨x, hx, _⟩ := ht 0 (fun _ _ ↦ le_rfl)
    exact ⟨f x, x, hx, le_rfl⟩
  have hcv : Convex ℝ U := by
    rintro y ⟨x, hx, hxy⟩ z ⟨w, hw, hwz⟩ a c ha hc' hs
    exact ⟨_, hf.1 hx hw ha hc' hs, (hf.2 hx hw ha hc' hs).trans
      (add_le_add (smul_le_smul_of_nonneg_left hxy ha) (smul_le_smul_of_nonneg_left hwz hc'))⟩
  change b ∈ U
  by_contra hb
  obtain ⟨φ, a, hba, ha⟩ :=
    geometric_hahn_banach_point_closed hcv (closed_upper_image hc hcl) hb
  obtain ⟨x, hx, hxφ⟩ := ht φ (nonneg_of_boundedBelow_on_upperSet hn hu φ ha)
  exact (not_lt_of_ge hxφ) (hba.trans (ha (f x) ⟨x, hx, le_rfl⟩))

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- With a weakly compact domain, ordinary continuity and order convexity suffice.
A continuous functional on a product remains continuous when only its first factor is
given the weak topology. This transfers closedness of the convex epigraph. -/
theorem simultaneous_le_weak [OrderClosedTopology B] [SeparatingDual ℝ E] {C : Set E}
    (hc : IsCompact (toWeakSpace ℝ E '' C)) {f : E → B} (hf : ConvexOn ℝ C f)
    (hcont : Continuous f) (b : B)
    (ht : ∀ φ : StrongDual ℝ B, (∀ z : B, 0 ≤ z → 0 ≤ φ z) →
      ∃ x ∈ C, φ (f x) ≤ φ b) :
    ∃ x ∈ C, f x ≤ b := by
  let L := (toWeakSpace ℝ E).symm.toLinearMap
  have hc' : IsCompact (L ⁻¹' C) := by
    have heq : L ⁻¹' C = toWeakSpace ℝ E '' C := by
      ext x
      constructor
      · exact fun h ↦ ⟨L x, h, (toWeakSpace ℝ E).apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    exact heq.symm ▸ hc
  have hC : IsClosed C := hc'.isClosed.preimage (toWeakSpaceCLM ℝ E).continuous
  let Epi := {p : E × B | p.1 ∈ C ∧ f p.1 ≤ p.2}
  have hEpi : IsClosed Epi :=
    (hC.preimage continuous_fst).inter (isClosed_le (hcont.comp continuous_fst) continuous_snd)
  let L' := L.prodMap (LinearMap.id : B →ₗ[ℝ] B)
  have hcl : IsClosed (L' ⁻¹' Epi) := by
    have heval (φ : StrongDual ℝ (E × B)) : Continuous (L'.dualMap φ) := by
      let φ₁ := φ.comp (ContinuousLinearMap.inl ℝ E B)
      let φ₂ := φ.comp (ContinuousLinearMap.inr ℝ E B)
      have h₁ : Continuous (fun z : WeakSpace ℝ E ↦ φ₁ (L z)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ₁
      refine ((h₁.comp continuous_fst).add (φ₂.continuous.comp continuous_snd)).congr ?_
      intro z
      change φ (L z.1, 0) + φ (0, z.2) = φ (L z.1, z.2)
      rw [← map_add]
      simp
    apply isClosed_of_closure_subset
    intro z hz
    change L' z ∈ Epi
    by_contra hz'
    obtain ⟨φ, a, hzφ, ha⟩ := geometric_hahn_banach_point_closed hf.convex_epigraph hEpi hz'
    have hmem : L' ⁻¹' Epi ⊆ {w | a ≤ φ (L' w)} := fun w hw ↦ (ha (L' w) hw).le
    have hhalf : IsClosed {w | a ≤ φ (L' w)} := isClosed_le continuous_const (heval φ)
    exact hzφ.not_ge (closure_minimal hmem hhalf hz)
  obtain ⟨x, hx, hx'⟩ := simultaneous_le hc' (hf.comp_linearMap L) hcl b (by
    intro φ hφ
    obtain ⟨x, hx, hx'⟩ := ht φ hφ
    exact ⟨toWeakSpace ℝ E x, hx, hx'⟩)
  exact ⟨L x, hx, hx'⟩

end Microstates.Separation
