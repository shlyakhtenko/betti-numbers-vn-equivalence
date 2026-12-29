import Microstates.UnitaryLimit

/-! The target group in the metric argument of Lemma 5.3. -/
namespace Microstates.TraceUnitary
open CStarAbsorption Filter
open scoped Topology ComplexOrder
noncomputable section
section Algebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)

def U (_τ : FaithfulTracialState A) : Type _ := ↥(unitary A)
instance : Group (U τ) := inferInstanceAs (Group (unitary A))

def forget : U τ ≃* unitary A := MulEquiv.refl (unitary A)

def embed (u : U τ) : TraceHilbert (faithfulTraceOfState τ) :=
  traceHilbertInclusion (faithfulTraceOfState τ) (forget τ u).val

instance : MetricSpace (U τ) := MetricSpace.induced (embed τ)
  (fun _ _ h => (forget τ).injective (Subtype.ext (traceHilbertInclusion_injective _ h))) inferInstance

theorem isometry : Isometry (embed τ) := by
  exact MetricSpace.isometry_induced (embed τ)
    (fun _ _ h => (forget τ).injective (Subtype.ext (traceHilbertInclusion_injective _ h)))

theorem distance (u v : U τ) :
    dist u v = StageTests.d τ (forget τ u) (forget τ v) := by
  rw [← (isometry τ).dist_eq,dist_eq_norm,embed,embed,← map_sub]
  rfl

instance : IsTopologicalGroup (U τ) where
  continuous_inv := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    simp only [distance,map_inv,StageTests.inverse]
  continuous_mul := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    refine ⟨ε/2,half_pos he,?_⟩
    intro y hy
    rw [Prod.dist_eq,max_lt_iff] at hy
    simp only [distance,map_mul] at hy ⊢
    exact (StageTests.product τ _ _ _ _).trans_lt (by linarith [hy.1,hy.2])

theorem observable :
    Continuous (fun u : U τ => τ.positiveMap (forget τ u).val) := by
  have h := (continuous_const (y := traceHilbertInclusion (faithfulTraceOfState τ) 1)).inner
    (𝕜 := ℂ) (isometry τ).continuous
  simpa only [embed,traceHilbertInclusion_inner,star_one,one_mul] using h

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem complete (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) :
    CompleteSpace (U τ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨v,hv⟩ := UnitaryLimit.exists_limit V τ hnormal (fun n => forget τ (u n))
    ((isometry τ).uniformContinuous.comp_cauchySeq hu)
  exact ⟨(forget τ).symm v, (isometry τ).tendsto_nhds_iff.mpr hv⟩

end
end Microstates.TraceUnitary
