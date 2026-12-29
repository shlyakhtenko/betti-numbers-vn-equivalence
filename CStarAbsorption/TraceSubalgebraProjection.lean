import CStarAbsorption.TraceRightMultiplication
import CStarAbsorption.BicommutantVectorApproximation

/-! The actual Hilbert projection onto the L2 closure of a tracial subalgebra. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem traceHilbertRight_star (φ : FaithfulTracialState A) (a : A) :
    traceHilbertRight φ (star a) = star (traceHilbertRight φ a) := by
  refine traceHilbert_operator_ext φ _ _ (fun x =>
    (traceHilbertInclusion_dense (faithfulTraceOfState φ)).eq_of_inner_left ℂ (fun y => ?_))
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    traceHilbertRight_inclusion, traceHilbertInclusion_inner, star_mul, star_star, mul_assoc]
  simpa only [mul_assoc] using (faithfulTraceOfState φ).tracial a (star x * y)

noncomputable def traceSubalgebraSpace (φ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) :
    Submodule ℂ (TraceHilbert (faithfulTraceOfState φ)) :=
  (coreTraceInclusion (faithfulTraceOfState φ) S).range.topologicalClosure

noncomputable instance traceSubalgebraSpace_complete (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) : CompleteSpace (traceSubalgebraSpace φ S) :=
  inferInstanceAs (CompleteSpace (coreTraceInclusion (faithfulTraceOfState φ) S).range.topologicalClosure)

noncomputable def traceSubalgebraProjection (φ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) :
    TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ) :=
  (traceSubalgebraSpace φ S).starProjection

theorem traceSubalgebraSpace_inclusion_mem (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : a ∈ S) :
    traceHilbertInclusion (faithfulTraceOfState φ) a ∈ traceSubalgebraSpace φ S :=
  (coreTraceInclusion (faithfulTraceOfState φ) S).range.le_topologicalClosure ⟨⟨a, ha⟩, rfl⟩

theorem traceSubalgebraProjection_fixes (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : a ∈ S) :
    traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a) =
      traceHilbertInclusion (faithfulTraceOfState φ) a :=
  (traceSubalgebraSpace φ S).starProjection_eq_self_iff.mpr
    (traceSubalgebraSpace_inclusion_mem φ S ha)

theorem traceSubalgebraSpace_left_invariant (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : a ∈ S) :
    Set.MapsTo (traceHilbertLeft φ a) (traceSubalgebraSpace φ S) (traceSubalgebraSpace φ S) := by
  have h : Set.MapsTo (traceHilbertLeft φ a)
      (coreTraceInclusion (faithfulTraceOfState φ) S).range
      (coreTraceInclusion (faithfulTraceOfState φ) S).range := by
    rintro x ⟨b, rfl⟩
    exact ⟨⟨a * b, S.mul_mem ha b.property⟩, (traceHilbertLeft_inclusion φ a b).symm⟩
  exact h.closure (traceHilbertLeft φ a).continuous

theorem traceSubalgebraSpace_right_invariant (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : a ∈ S) :
    Set.MapsTo (traceHilbertRight φ a) (traceSubalgebraSpace φ S) (traceSubalgebraSpace φ S) := by
  have h : Set.MapsTo (traceHilbertRight φ a)
      (coreTraceInclusion (faithfulTraceOfState φ) S).range
      (coreTraceInclusion (faithfulTraceOfState φ) S).range := by
    rintro x ⟨b, rfl⟩
    exact ⟨⟨b * a, S.mul_mem b.property ha⟩, (traceHilbertRight_inclusion φ a b).symm⟩
  exact h.closure (traceHilbertRight φ a).continuous

theorem projection_commutes_of_star_invariant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Submodule ℂ H) [CompleteSpace K] (T : H →L[ℂ] H)
    (hT : Set.MapsTo T K K) (hs : Set.MapsTo (star T : H →L[ℂ] H) K K) :
    T * K.starProjection = K.starProjection * T := by
  have ho : Set.MapsTo T Kᗮ Kᗮ := fun x hx =>
    (Submodule.mem_orthogonal _ _).mpr (fun y hy =>
      (ContinuousLinearMap.adjoint_inner_left T x y).symm.trans
        (Submodule.inner_right_of_mem_orthogonal (hs hy) hx))
  exact ContinuousLinearMap.ext (fun x =>
    (Submodule.eq_starProjection_of_mem_orthogonal (hT (K.starProjection_apply_mem x))
      (show T x - T (K.starProjection x) ∈ Kᗮ from
        (map_sub T x (K.starProjection x)) ▸ ho (K.sub_starProjection_mem_orthogonal x))).symm)

theorem traceSubalgebraProjection_left_commutes (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : a ∈ S) :
    traceHilbertLeft φ a * traceSubalgebraProjection φ S =
      traceSubalgebraProjection φ S * traceHilbertLeft φ a := by
  apply projection_commutes_of_star_invariant (traceSubalgebraSpace φ S)
    (traceHilbertLeft φ a) (traceSubalgebraSpace_left_invariant φ S ha)
  simpa only [traceHilbertLeft_star] using
    traceSubalgebraSpace_left_invariant φ S (S.star_mem' ha)

theorem traceSubalgebraProjection_right_commutes (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) {a : A} (ha : a ∈ S) :
    traceHilbertRight φ a * traceSubalgebraProjection φ S =
      traceSubalgebraProjection φ S * traceHilbertRight φ a := by
  apply projection_commutes_of_star_invariant (traceSubalgebraSpace φ S)
    (traceHilbertRight φ a) (traceSubalgebraSpace_right_invariant φ S ha)
  simpa only [traceHilbertRight_star] using
    traceSubalgebraSpace_right_invariant φ S (S.star_mem' ha)

theorem traceSubalgebraProjection_norm_le (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (ξ : TraceHilbert (faithfulTraceOfState φ)) :
    ‖traceSubalgebraProjection φ S ξ‖ ≤ ‖ξ‖ :=
  (traceSubalgebraSpace φ S).norm_starProjection_apply_le ξ

theorem traceSubalgebraProjection_trace_vector (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (ξ : TraceHilbert (faithfulTraceOfState φ)) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (traceSubalgebraProjection φ S ξ) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1) ξ :=
  ((traceSubalgebraSpace φ S).inner_starProjection_left_eq_right
    (traceHilbertInclusion (faithfulTraceOfState φ) 1) ξ).symm.trans
      (congrArg (fun z => inner ℂ z ξ) (traceSubalgebraProjection_fixes φ S S.one_mem))

theorem traceSubalgebraProjection_trace (φ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A) (a : A) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (traceSubalgebraProjection φ S (traceHilbertInclusion (faithfulTraceOfState φ) a)) =
      φ.positiveMap a := by
  rw [traceSubalgebraProjection_trace_vector, traceHilbertInclusion_inner, star_one, one_mul]
  rfl

end CStarAbsorption
