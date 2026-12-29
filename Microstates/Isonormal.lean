import Microstates.GaussianBasis
import Microstates.GaussianLimit
import Microstates.GaussianAction
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Construct an invariant Gaussian probability on the path space of an arbitrary
real Hilbert space, including the case of an uncountable Hilbert basis. -/
namespace Microstates.Isonormal

open MeasureTheory ProbabilityTheory GaussianAction
open scoped symmDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem isometry {ι : Type*} (b : HilbertBasis ι ℝ H) :
    ∃ W : H →ₗᵢ[ℝ] Lp ℝ 2 (GaussianBasis.μ ι),
      ∀ i, W (b i) = GaussianBasis.coord i := by
  classical
  let h := (GaussianBasis.orthonormal ι).orthogonalFamily
  refine ⟨h.linearIsometry.comp b.repr.toLinearIsometry, ?_⟩
  intro i
  change h.linearIsometry (b.repr (b i)) = _
  rw [b.repr_self, h.linearIsometry_apply_single]
  exact one_smul ℝ _

omit [CompleteSpace H] in
theorem exists_gaussian {ι : Type*} (b : HilbertBasis ι ℝ H) :
    ∃ W : H →ₗᵢ[ℝ] Lp ℝ 2 (GaussianBasis.μ ι),
      ∀ x, (GaussianBasis.μ ι).map (W x) = gaussianReal 0 (‖x‖₊ ^ 2) := by
  obtain ⟨W,hW⟩ := isometry b
  refine ⟨W, GaussianLimit.law_of_dense W
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) ?_⟩
  intro x hx
  have h : Submodule.span ℝ (Set.range b) ≤
      (Submodule.span ℝ (Set.range GaussianBasis.coord)).comap W.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i,(hW i).symm⟩
  simpa only [W.nnnorm_map] using GaussianBasis.map_of_mem_span (x := W x) (h hx)

variable (H)

theorem invariant_law :
    ∃ ν : Measure (H → ℝ), IsProbabilityMeasure ν ∧
      (∀ x y : H, ∀ᵐ f ∂ν, coord (x + y) f = coord x f + coord y f) ∧
      (∀ x : H, ν.map (coord x) = gaussianReal 0 (‖x‖₊ ^ 2)) ∧
      ∀ T : H ≃ₗᵢ[ℝ] H, MeasurePreserving (shift T) ν ν := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ H
  obtain ⟨W,hW⟩ := exists_gaussian b
  exact ⟨pathLaw W, inferInstance, coord_add_ae W, coord_law W hW, measurePreserving_shift W hW⟩

variable {H}

noncomputable def cut (x : H) : Set ((H → ℝ) × ℝ) :=
  Overlap.subgraph (Overlap.vector coord (Real.sqrt 2 • x))

noncomputable def move (T : H ≃ₗᵢ[ℝ] H) :=
  Prod.map (shift T) (id : ℝ → ℝ)

omit [CompleteSpace H] in
theorem move_one (p : (H → ℝ) × ℝ) : move (1 : H ≃ₗᵢ[ℝ] H) p = p := rfl

omit [CompleteSpace H] in
theorem move_mul (T S : H ≃ₗᵢ[ℝ] H) (p : (H → ℝ) × ℝ) :
    move (T * S) p = move T (move S p) := rfl

omit [CompleteSpace H] in
theorem cut_measurable (x : H) : MeasurableSet (cut x) :=
  Overlap.measurableSet_subgraph (((measurable_coord _).sub measurable_const).exp)

omit [CompleteSpace H] in
theorem move_cut (T : H ≃ₗᵢ[ℝ] H) (x : H) :
    move T ⁻¹' cut (T x) = cut x := by
  ext p
  simp only [cut, Overlap.subgraph, regionBetween, Set.mem_preimage, Set.mem_setOf_eq,
    Set.mem_univ, Pi.zero_apply, move, Prod.map_fst, Prod.map_snd, id_eq, Overlap.vector, coord_shift, map_smul,
    LinearIsometryEquiv.symm_apply_apply, norm_smul, T.norm_map]

/-- In the path model the subgraphs have unit mass. Every orthogonal change of
coordinates acts by a measure-preserving transformation. -/
theorem realization (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ ν : Measure (H → ℝ), IsProbabilityMeasure ν ∧
      (∀ T : H ≃ₗᵢ[ℝ] H, MeasurePreserving (move T) (ν.prod volume) (ν.prod volume)) ∧
      (∀ x : H, ν.prod volume (cut x) = 1) ∧
      ∀ x y : H,
        let d := (ν.prod volume).real (cut x ∆ cut y) / 2
        1 - Real.exp (-(‖x - y‖ ^ 2)) ≤ d ∧ d ≤ Real.sqrt (2 * ‖x - y‖ ^ 2) := by
  obtain ⟨ν, hν, hadd, hlaw, hshift⟩ := invariant_law H
  refine ⟨ν, hν, fun T => (hshift T).prod (MeasurePreserving.id volume), ?_, ?_⟩
  · intro x
    exact Overlap.subgraph_measure (Overlap.vector_unit hadd hlaw _)
  · exact Overlap.gaussian_subgraph_displacement hadd hlaw measurable_coord

end Microstates.Isonormal
