import CStarAbsorption.RightModel

/-! # Algebraic cyclicity of the vacuum

Every list-basis vector is in the polynomial orbit, before taking norm closure.
The induction retains the annihilated vector as well as the basis vector.
-/

namespace CStarAbsorption

open Complementation

noncomputable def modelPolynomialAlgebra (G : Type*) [Group G] :
    StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G) :=
  StarAlgebra.adjoin ℂ (Set.range (listLeft G) ∪ {semicircularOperator G})

noncomputable def algebraVacuumOrbit {G : Type*} [One G]
    (A : StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G)) :
    Submodule ℂ (ListHilbert G) where
  carrier := {ξ | ∃ x ∈ A, x (vacuum G) = ξ}
  zero_mem' := ⟨0, A.zero_mem, rfl⟩
  add_mem' := by
    rintro ξ η ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, A.add_mem hx hy, rfl⟩
  smul_mem' := by
    rintro c ξ ⟨x, hx, rfl⟩
    exact ⟨c • x, A.smul_mem hx c, rfl⟩

theorem vacuum_mem_algebraVacuumOrbit {G : Type*} [One G]
    (A : StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G)) :
    vacuum G ∈ algebraVacuumOrbit A := ⟨1, A.one_mem, rfl⟩

theorem algebraVacuumOrbit_apply {G : Type*} [One G]
    (A : StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G))
    {x : ListHilbert G →L[ℂ] ListHilbert G} (hx : x ∈ A)
    {ξ : ListHilbert G} (hξ : ξ ∈ algebraVacuumOrbit A) :
    x ξ ∈ algebraVacuumOrbit A := by
  obtain ⟨y, hy, rfl⟩ := hξ
  exact ⟨x * y, A.mul_mem hx hy, rfl⟩

theorem listLeft_mem_modelPolynomialAlgebra {G : Type*} [Group G] (g : G) :
    listLeft G g ∈ modelPolynomialAlgebra G :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_left _ (Set.mem_range_self g))

theorem semicircular_mem_modelPolynomialAlgebra (G : Type*) [Group G] :
    semicircularOperator G ∈ modelPolynomialAlgebra G :=
  StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_right _ (Set.mem_singleton _))

theorem basis_and_annihilation_mem_orbit {G : Type*} [Group G] (t : List G) (g : G) :
    groupDelta (g, t) ∈ algebraVacuumOrbit (modelPolynomialAlgebra G) ∧
      star (creation G) (groupDelta (g, t)) ∈
        algebraVacuumOrbit (modelPolynomialAlgebra G) := by
  induction t generalizing g with
  | nil =>
    constructor
    · have h := algebraVacuumOrbit_apply (modelPolynomialAlgebra G)
        (listLeft_mem_modelPolynomialAlgebra g)
        (vacuum_mem_algebraVacuumOrbit (modelPolynomialAlgebra G))
      simpa only [vacuum, listLeft_delta, mul_one] using h
    · rw [annihilation_singleton]
      exact Submodule.zero_mem _
  | cons h t ih =>
    have hcre : creation G (groupDelta (h, t)) ∈
        algebraVacuumOrbit (modelPolynomialAlgebra G) := by
      have hs := algebraVacuumOrbit_apply (modelPolynomialAlgebra G)
        (semicircular_mem_modelPolynomialAlgebra G) (ih h).1
      simpa only [semicircularOperator, ContinuousLinearMap.add_apply,
        add_sub_cancel_right] using
        (algebraVacuumOrbit (modelPolynomialAlgebra G)).sub_mem hs (ih h).2
    constructor
    · have hg := algebraVacuumOrbit_apply (modelPolynomialAlgebra G)
        (listLeft_mem_modelPolynomialAlgebra g) hcre
      simpa only [creation_delta, listLeft_delta, prependIdentity, mul_one] using hg
    · by_cases hg : g = 1
      · subst g
        rw [annihilation_identity_head]
        exact (ih h).1
      · rw [annihilation_nonidentity g hg]
        exact Submodule.zero_mem _

theorem polynomialVacuumOrbit_dense (G : Type*) [Group G] :
    Dense (algebraVacuumOrbit (modelPolynomialAlgebra G) : Set (ListHilbert G)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← groupDelta_dense_span (ListWord G)]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, t⟩, rfl⟩
  exact (basis_and_annihilation_mem_orbit t g).1

noncomputable def rightPolynomialAlgebra (G : Type*) [Group G] :
    StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G) :=
  (modelPolynomialAlgebra G).map ((reflection G).conjStarAlgEquiv : _ →⋆ₐ[ℂ] _)

theorem right_basis_mem_orbit {G : Type*} [Group G] (w : ListWord G) :
    groupDelta w ∈ algebraVacuumOrbit (rightPolynomialAlgebra G) := by
  obtain ⟨x, hx, heq⟩ :=
    (basis_and_annihilation_mem_orbit (reflectWord w).2 (reflectWord w).1).1
  refine ⟨(reflection G).conjStarAlgEquiv x, ?_, ?_⟩
  · exact StarSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  · have hv : (reflection G).symm (vacuum G) = vacuum G := by
      simp only [vacuum, reflection_symm_delta, reflectWord_singleton, inv_one]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hv, heq,
      reflection_delta, Prod.eta, reflectWord_involutive]

theorem rightPolynomialVacuumOrbit_dense (G : Type*) [Group G] :
    Dense (algebraVacuumOrbit (rightPolynomialAlgebra G) : Set (ListHilbert G)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← groupDelta_dense_span (ListWord G)]
  apply Submodule.topologicalClosure_mono
  exact Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact right_basis_mem_orbit w)

end CStarAbsorption
