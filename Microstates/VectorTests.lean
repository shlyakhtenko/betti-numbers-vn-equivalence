import Microstates.Separation
import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite weighted tests for the separation step in Lemma 2.4

One may index the scalar inequalities by representations and test vectors. A finite
nonnegative weighted combination is the natural test on a finite direct sum with the
vectors scaled by the square roots of the weights. Here we prove the abstract passage
from these tests to a simultaneous witness, independently of the representation theory.
-/

namespace Microstates.VectorTests

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [SeparatingDual ℝ E] {C : Set E}

/-- For finitely many coordinates, positive linear functionals are nonnegative weighted sums. -/
theorem finite_simultaneous_le [Fintype ι] (hc : IsCompact (toWeakSpace ℝ E '' C))
    (hcv : Convex ℝ C) (f : ι → E → ℝ) (hf : ∀ i, ConvexOn ℝ C (f i))
    (hcont : ∀ i, Continuous (f i)) (b : ι → ℝ)
    (ht : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      ∃ x ∈ C, (∑ i, w i * f i x) ≤ ∑ i, w i * b i) :
    ∃ x ∈ C, ∀ i, f i x ≤ b i := by
  classical
  let F : E → ι → ℝ := fun x i ↦ f i x
  have hF : ConvexOn ℝ C F :=
    ⟨hcv, fun _ hx _ hy _ _ ha hb hab i ↦ (hf i).2 hx hy ha hb hab⟩
  refine Separation.simultaneous_le_weak hc hF (continuous_pi hcont) b ?_
  intro φ hφ
  let w : ι → ℝ := fun i ↦ φ (Pi.single i 1)
  have hw : ∀ i, 0 ≤ w i := fun i ↦ hφ _ (Pi.single_nonneg.mpr zero_le_one)
  have hsum (y : ι → ℝ) : φ y = ∑ i, w i * y i := by
    calc
      φ y = φ (∑ i, y i • Pi.single (M := fun _ ↦ ℝ) i 1) :=
        congrArg φ (pi_eq_sum_univ' y)
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  obtain ⟨x, hx, h⟩ := ht w hw
  refine ⟨x, hx, ?_⟩
  rw [hsum, hsum]
  exact h

/-- On a weakly compact convex set, witnesses for all finite nonnegative weighted tests
give one witness for every scalar inequality, even for an infinite index set. The empty
test supplies a point of the domain if the index set itself is empty. -/
theorem simultaneous_le (hc : IsCompact (toWeakSpace ℝ E '' C))
    (hcv : Convex ℝ C) (f : ι → E → ℝ) (hf : ∀ i, ConvexOn ℝ C (f i))
    (hcont : ∀ i, Continuous (f i)) (b : ι → ℝ)
    (ht : ∀ (s : Finset ι) (w : s → ℝ), (∀ i, 0 ≤ w i) →
      ∃ x ∈ C, (∑ i : s, w i * f i x) ≤ ∑ i : s, w i * b i) :
    ∃ x ∈ C, ∀ i, f i x ≤ b i := by
  let T := fun i ↦ toWeakSpace ℝ E '' {x ∈ C | f i x ≤ b i}
  have hC : IsClosed C := by
    have h := hc.isClosed.preimage (toWeakSpaceCLM ℝ E).continuous
    change IsClosed (toWeakSpace ℝ E ⁻¹' (toWeakSpace ℝ E '' C)) at h
    rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective] at h
  have hclosed (i : ι) : IsClosed (T i) := by
    have h : IsClosed {x ∈ C | f i x ≤ b i} :=
      hC.inter (isClosed_le (hcont i) continuous_const)
    apply isClosed_of_closure_subset
    unfold T
    rw [← ((hf i).convex_le (b i)).toWeakSpace_closure ℝ, h.closure_eq]
  have hfinite (s : Finset ι) : (toWeakSpace ℝ E '' C ∩ ⋂ i ∈ s, T i).Nonempty := by
    obtain ⟨x, hx, hxs⟩ := finite_simultaneous_le hc hcv (fun i : s ↦ f i)
      (fun i ↦ hf i) (fun i ↦ hcont i) (fun i ↦ b i) (ht s)
    exact ⟨_, ⟨x, hx, rfl⟩, Set.mem_iInter₂.mpr fun i hi ↦ ⟨x, ⟨hx, hxs ⟨i, hi⟩⟩, rfl⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hall⟩ := hc.inter_iInter_nonempty T hclosed hfinite
  refine ⟨x, hx, fun i ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := Set.mem_iInter.mp hall i
  exact (toWeakSpace ℝ E).injective heq ▸ hy.2

end Microstates.VectorTests
