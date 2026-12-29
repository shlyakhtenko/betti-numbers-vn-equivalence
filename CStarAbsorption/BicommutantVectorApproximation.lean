import CStarAbsorption.SpatialBicommutant
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! One-vector approximation by a unital operator star algebra. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def operatorOrbit (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) :
    Submodule ℂ H := (cyclicEvaluation S.subtype.toAlgHom Ω).range

noncomputable def closedOperatorOrbit (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) :
    Submodule ℂ H := (operatorOrbit S Ω).topologicalClosure

theorem operatorOrbit_invariant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (a : S) : Set.MapsTo a.val (operatorOrbit S Ω) (operatorOrbit S Ω) :=
  fun _ hx => match hx with | ⟨b, hb⟩ => hb ▸
    (show a.val (cyclicEvaluation S.subtype.toAlgHom Ω b) ∈ operatorOrbit S Ω from
      ⟨a * b, rfl⟩)

theorem closedOperatorOrbit_invariant (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (a : S) : Set.MapsTo a.val (closedOperatorOrbit S Ω) (closedOperatorOrbit S Ω) :=
  (operatorOrbit_invariant S Ω a).closure a.val.continuous

theorem closedOperatorOrbit_orthogonal_invariant
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (a : S) :
    Set.MapsTo a.val (closedOperatorOrbit S Ω)ᗮ (closedOperatorOrbit S Ω)ᗮ :=
  fun x hx => (Submodule.mem_orthogonal _ _).mpr (fun y hy =>
    (ContinuousLinearMap.adjoint_inner_left a.val x y).symm.trans
      (Submodule.inner_right_of_mem_orthogonal
        (closedOperatorOrbit_invariant S Ω (star a) hy) hx))

noncomputable instance closedOperatorOrbit_complete
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) :
    CompleteSpace (closedOperatorOrbit S Ω) :=
  inferInstanceAs (CompleteSpace (operatorOrbit S Ω).topologicalClosure)

theorem closedOperatorOrbit_projection_commutes
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (a : S) :
    a.val * (closedOperatorOrbit S Ω).starProjection =
      (closedOperatorOrbit S Ω).starProjection * a.val :=
  ContinuousLinearMap.ext (fun x =>
    (Submodule.eq_starProjection_of_mem_orthogonal
      (closedOperatorOrbit_invariant S Ω a
        ((closedOperatorOrbit S Ω).starProjection_apply_mem x))
      (show a.val x - a.val ((closedOperatorOrbit S Ω).starProjection x) ∈
          (closedOperatorOrbit S Ω)ᗮ from
        (map_sub a.val x ((closedOperatorOrbit S Ω).starProjection x)) ▸
          closedOperatorOrbit_orthogonal_invariant S Ω a
            ((closedOperatorOrbit S Ω).sub_starProjection_mem_orthogonal x))).symm)

theorem operatorOrbit_vacuum_mem (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) :
    Ω ∈ operatorOrbit S Ω := ⟨1, by simp [cyclicEvaluation]⟩

theorem bicommutant_vector_mem_closedOrbit
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) :
    T Ω ∈ closedOperatorOrbit S Ω :=
  let K := closedOperatorOrbit S Ω
  let hP : K.starProjection ∈ Set.centralizer (S : Set (H →L[ℂ] H)) :=
    fun a ha => closedOperatorOrbit_projection_commutes S Ω ⟨a, ha⟩
  let hΩ : K.starProjection Ω = Ω :=
    K.starProjection_eq_self_iff.mpr
      ((operatorOrbit S Ω).le_topologicalClosure (operatorOrbit_vacuum_mem S Ω))
  K.starProjection_eq_self_iff.mp
    ((DFunLike.congr_fun (hT K.starProjection hP) Ω).trans (congrArg T hΩ))

theorem bicommutant_vector_approximation
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))))
    (ε : ℝ) (hε : 0 < ε) : ∃ a : S, ‖(T - a.val) Ω‖ < ε :=
  match Metric.mem_closure_iff.mp (bicommutant_vector_mem_closedOrbit S Ω T hT) ε hε with
  | ⟨x, ⟨a, ha⟩, hx⟩ => ⟨a, by
      simpa only [← ha, dist_eq_norm, ContinuousLinearMap.sub_apply, cyclicEvaluation,
        LinearMap.coe_mk, AddHom.coe_mk, StarAlgHom.coe_toAlgHom, StarSubalgebra.coe_subtype]
        using hx⟩

theorem represented_bicommutant_vector_approximation
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : StarSubalgebra ℂ A) (Ω : H)
    (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (ρ '' (S : Set A))))
    (ε : ℝ) (hε : 0 < ε) : ∃ a ∈ S, ‖(T - ρ a) Ω‖ < ε :=
  match bicommutant_vector_approximation (S.map ρ) Ω T hT ε hε with
  | ⟨a, ha⟩ => match a.property with
    | ⟨b, hb, he⟩ => ⟨b, hb, he.symm ▸ ha⟩

theorem represented_bicommutant_finite_vector_approximation
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : StarSubalgebra ℂ A) (Ω : H)
    (F : Set (H →L[ℂ] H)) (hF : F.Finite)
    (hFS : F ⊆ Set.centralizer (Set.centralizer (ρ '' (S : Set A))))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Set A, G.Finite ∧ G ⊆ S ∧ ∀ T ∈ F, ∃ a ∈ G, ‖(T - ρ a) Ω‖ < ε :=
  letI := hF.fintype
  let hw (T : F) := represented_bicommutant_vector_approximation
    ρ S Ω T.val (hFS T.property) ε hε
  let b (T : F) := (hw T).choose
  ⟨Set.range b, Set.finite_range b,
    (fun _ h => match h with | ⟨T, he⟩ => he ▸ (hw T).choose_spec.1),
    fun T hT => ⟨b ⟨T, hT⟩, ⟨⟨T, hT⟩, rfl⟩, (hw ⟨T, hT⟩).choose_spec.2⟩⟩

end CStarAbsorption
