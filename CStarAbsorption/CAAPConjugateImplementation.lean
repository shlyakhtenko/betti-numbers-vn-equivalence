import CStarAbsorption.CAAPConverse
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! Unitary conjugation of the implementation algebra in relative norm-CAAP. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

noncomputable def unitaryConjugateAlgebra (T : unitary B) (E : StarSubalgebra ℂ B) :
    StarSubalgebra ℂ B := E.map (Unitary.conjStarAlgAut ℂ B T : B →⋆ₐ[ℂ] B)

theorem conjugateImplementer_unitary (α : B ≃⋆ₐ[ℂ] B) (T : unitary B) {U : B}
    (hU : U ∈ unitary B) : α T * U * star (T : B) ∈ unitary B :=
  (unitary B).mul_mem ((unitary B).mul_mem (Unitary.map_mem α T.property) hU)
    (Unitary.star_mem T.property)

theorem conjugateImplementer_norm (α : B ≃⋆ₐ[ℂ] B) (T : unitary B) {U : B}
    (hU : U ∈ unitary B) :
    ‖α T * U * star (T : B) - 1‖ ≤ ‖α T - T‖ + ‖U - 1‖ := by
  calc
    ‖α T * U * star (T : B) - 1‖ = ‖(α T * U - T) * star (T : B)‖ := by
      rw [sub_mul, (Unitary.mem_iff.mp T.property).2]
    _ = ‖α T * U - T‖ := CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem T.property)
    _ = ‖(α T - T) * U + (T : B) * (U - 1)‖ := by congr 1; noncomm_ring
    _ ≤ ‖(α T - T) * U‖ + ‖(T : B) * (U - 1)‖ := norm_add_le _ _
    _ = ‖α T - T‖ + ‖U - 1‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ hU, CStarRing.norm_mem_unitary_mul _ T.property]

theorem conjugateImplementer_implements (α : B ≃⋆ₐ[ℂ] B) (T : unitary B) (U x : B)
    (hx : α x = U * x * star U) :
    α ((T : B) * x * star (T : B)) =
      (α T * U * star (T : B)) * ((T : B) * x * star (T : B)) *
        star (α T * U * star (T : B)) := by
  rw [map_mul, map_mul, map_star, hx]
  simp only [star_mul, star_star, mul_assoc, ← mul_assoc (star (T : B)) (T : B),
    (Unitary.mem_iff.mp T.property).1, one_mul]

theorem relativeNormCAAPWithImplementation_conjugate
    (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B) (T : unitary B) (hTA : (T : B) ∈ A)
    (h : RelativeNormCAAPWithImplementation τ A Q E) :
    RelativeNormCAAPWithImplementation τ A Q (unitaryConjugateAlgebra T E) :=
  fun F hF hFA z η ε κ hη hε hκ =>
    match h (insert (T : B) F) (hF.insert _) (Set.insert_subset_iff.mpr ⟨hTA, hFA⟩)
        z (min η (κ / 2)) ε (κ / 2) (lt_min hη (half_pos hκ)) hε (half_pos hκ) with
    | ⟨α, U, ht, hf, hm, hb, hl, hr, hU, hi⟩ =>
      let hu := Unitary.mem_iff.mpr ⟨hl, hr⟩
      let hw := Unitary.mem_iff.mp (conjugateImplementer_unitary α T hu)
      ⟨α, α T * U * star (T : B), ht, hf,
        fun x hx => (hm x (Set.mem_insert_of_mem _ hx)).trans_le (min_le_left _ _), hb,
        hw.1, hw.2,
        ((conjugateImplementer_norm α T hu).trans_lt
          (add_lt_add ((hm T (Set.mem_insert _ _)).trans_le (min_le_right _ _)) hU)).trans_eq
          (add_halves κ),
        fun _ hx => match StarSubalgebra.mem_map.mp hx with
          | ⟨y, hy, hxy⟩ => hxy ▸ conjugateImplementer_implements α T U y (hi hy)⟩

theorem unitaryConjugateAlgebra_inverse (T : unitary B) (E : StarSubalgebra ℂ B) :
    unitaryConjugateAlgebra (star T) (unitaryConjugateAlgebra T E) = E := by
  change (E.map (Unitary.conjStarAlgAut ℂ B T : B →⋆ₐ[ℂ] B)).map
    (Unitary.conjStarAlgAut ℂ B (star T) : B →⋆ₐ[ℂ] B) = E
  rw [← Unitary.conjStarAlgAut_symm, StarSubalgebra.map_map]
  have he : ((Unitary.conjStarAlgAut ℂ B T).symm : B →⋆ₐ[ℂ] B).comp
      (Unitary.conjStarAlgAut ℂ B T : B →⋆ₐ[ℂ] B) = StarAlgHom.id ℂ B :=
    StarAlgHom.ext (fun x => (Unitary.conjStarAlgAut ℂ B T).symm_apply_apply x)
  rw [he, StarSubalgebra.map_id]

theorem relativeNormCAAPWithImplementation_conjugate_iff
    (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B) (T : unitary B) (hTA : (T : B) ∈ A) :
    RelativeNormCAAPWithImplementation τ A Q E ↔
      RelativeNormCAAPWithImplementation τ A Q (unitaryConjugateAlgebra T E) :=
  ⟨relativeNormCAAPWithImplementation_conjugate τ A Q E T hTA,
    fun h => (unitaryConjugateAlgebra_inverse T E) ▸
      relativeNormCAAPWithImplementation_conjugate τ A Q (unitaryConjugateAlgebra T E)
        (star T) (star_mem hTA) h⟩

theorem unitaryConjugateAlgebra_le (T : unitary B) (E A : StarSubalgebra ℂ B)
    (hTA : (T : B) ∈ A) (hEA : E ≤ A) : unitaryConjugateAlgebra T E ≤ A :=
  fun _ hx => match StarSubalgebra.mem_map.mp hx with
    | ⟨_, hy, hxy⟩ => hxy ▸ mul_mem (mul_mem hTA (hEA hy)) (star_mem hTA)

theorem unitaryConjugateAlgebra_isClosed (T : unitary B) (E : StarSubalgebra ℂ B)
    (hE : IsClosed (E : Set B)) : IsClosed (unitaryConjugateAlgebra T E : Set B) := by
  have hi : Isometry (Unitary.conjStarAlgAut ℂ B T) := StarAlgEquiv.isometry _
  exact hi.isClosedEmbedding.isClosedMap _ hE

end CStarAbsorption
