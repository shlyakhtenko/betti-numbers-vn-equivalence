import CStarAbsorption.VacuumCyclicity
import CStarAbsorption.RightGroupCommutation

/-! # Faithfulness of the concrete extension's vacuum state -/

namespace CStarAbsorption

open Complementation

theorem rightPolynomial_le_leftCentralizer (G : Type*) [Group G] :
    rightPolynomialAlgebra G ≤ StarSubalgebra.centralizer ℂ
      (Set.range (listLeft G) ∪ {semicircularOperator G}) := by
  let s := Set.range (listLeft G) ∪ {semicircularOperator G}
  have hs : ∀ y ∈ s, star y ∈ s := by
    rintro y (⟨g, rfl⟩ | rfl)
    · exact Set.mem_union_left _ ⟨g⁻¹, (listLeft_star g).symm⟩
    · exact Set.mem_union_right _ (semicircularOperator_selfadjoint G)
  have hc : ∀ x ∈ s, ∀ y ∈ s,
      y * (reflection G).conjStarAlgEquiv x = (reflection G).conjStarAlgEquiv x * y := by
    rintro x (⟨g, rfl⟩ | rfl) y (⟨h, rfl⟩ | rfl)
    · exact listLeft_listRight_commute h g
    · exact semicircular_listRight_commute g
    · rw [← rightSemicircular_eq_conjugate]
      exact listLeft_rightSemicircular_commute h
    · rw [← rightSemicircular_eq_conjugate]
      exact semicircular_rightSemicircular_commute G
  rw [rightPolynomialAlgebra, modelPolynomialAlgebra, StarAlgHom.map_adjoin]
  apply StarAlgebra.adjoin_le
  rintro _ ⟨x, hx, rfl⟩
  apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr
  intro y hy
  exact ⟨hc x hx y hy, hc x hx (star y) (hs y hy)⟩

theorem extension_le_rightCentralizer (G : Type*) [Group G] :
    extensionAlgebra G ≤ StarSubalgebra.centralizer ℂ
      (rightPolynomialAlgebra G : Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  apply StarSubalgebra.topologicalClosure_minimal
  · exact (StarAlgebra.adjoin_le_centralizer_centralizer ℂ _).trans
      (StarSubalgebra.centralizer_le ℂ _ _ (rightPolynomial_le_leftCentralizer G))
  · rw [StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _

theorem extension_commutes_right {G : Type*} [Group G] (x : extensionAlgebra G)
    (r : rightPolynomialAlgebra G) : x.val * r.val = r.val * x.val :=
  ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).mp
    (extension_le_rightCentralizer G x.property) r.val r.property).1.symm

theorem extension_vacuum_separating {G : Type*} [Group G] (x : extensionAlgebra G)
    (hzero : x.val (vacuum G) = 0) : x = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext_on (s := (algebraVacuumOrbit (rightPolynomialAlgebra G) : Set _))
    (by simpa only [Submodule.span_eq] using rightPolynomialVacuumOrbit_dense G)
  rintro ξ ⟨r, hr, rfl⟩
  rw [← ContinuousLinearMap.mul_apply, extension_commutes_right x ⟨r, hr⟩,
    ContinuousLinearMap.mul_apply, hzero, map_zero]
  rfl

theorem extensionState_faithful {G : Type*} [Group G] (x : extensionAlgebra G) :
    extensionState G (star x * x) = 0 ↔ x = 0 := by
  change vacuumFunctional (star x.val * x.val) = 0 ↔ x = 0
  rw [vacuumFunctional_square_eq_zero_iff]
  exact ⟨extension_vacuum_separating x, fun h => by simp [h]⟩

end CStarAbsorption
