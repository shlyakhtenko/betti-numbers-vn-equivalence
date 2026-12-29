import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Complex.Basic

/-! # Algebraic comparison of faithful realizations

Matching square moments detect the same relations. This supplies the algebraic
part of comparison; no continuity or completion conclusion is asserted here.
-/
namespace CStarAbsorption

variable {P A B : Type*} [Ring P] [Ring A] [Ring B]
  [Algebra ℂ P] [Algebra ℂ A] [Algebra ℂ B]
  [StarRing P] [StarRing A] [StarRing B]

theorem faithful_realization_zero_iff
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (hφ : ∀ a, φ (star a * a) = 0 ↔ a = 0)
    (hψ : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (hm : ∀ p, φ (f (star p * p)) = ψ (g (star p * p))) (p : P) :
    f p = 0 ↔ g p = 0 := by
  have h := hm p
  simpa only [map_mul, map_star, hφ, hψ] using (congrArg (fun z : ℂ => z = 0) h).to_iff

theorem faithful_realization_relations
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (hφ : ∀ a, φ (star a * a) = 0 ↔ a = 0)
    (hψ : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (hm : ∀ p, φ (f (star p * p)) = ψ (g (star p * p))) (p q : P) :
    f p = f q ↔ g p = g q := by
  simpa only [map_sub, sub_eq_zero] using
    faithful_realization_zero_iff f g φ ψ hφ hψ hm (p - q)

variable [StarModule ℂ A] [StarModule ℂ B]

noncomputable def realizationRangeMap (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (a : f.range) : g.range :=
  g.rangeRestrict (Classical.choose a.property)

theorem realizationRangeMap_apply (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q → g p = g q) (p : P) :
    realizationRangeMap f g (f.rangeRestrict p) = g.rangeRestrict p := by
  apply Subtype.ext
  exact h _ _ (Classical.choose_spec (f.rangeRestrict p).property)

theorem realization_range_surjective (f : P →⋆ₐ[ℂ] A) :
    Function.Surjective f.rangeRestrict := by
  rintro ⟨a, p, rfl⟩
  exact ⟨p, rfl⟩

noncomputable def realizationRangeHom (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q → g p = g q) : f.range →⋆ₐ[ℂ] g.range where
  toFun := realizationRangeMap f g
  map_one' := by
    rw [← map_one f.rangeRestrict, realizationRangeMap_apply f g h, map_one]
  map_zero' := by
    rw [← map_zero f.rangeRestrict, realizationRangeMap_apply f g h, map_zero]
  map_add' := by
    intro a b
    obtain ⟨p, rfl⟩ := realization_range_surjective f a
    obtain ⟨q, rfl⟩ := realization_range_surjective f b
    rw [← map_add, realizationRangeMap_apply f g h,
      realizationRangeMap_apply f g h, realizationRangeMap_apply f g h, map_add]
  map_mul' := by
    intro a b
    obtain ⟨p, rfl⟩ := realization_range_surjective f a
    obtain ⟨q, rfl⟩ := realization_range_surjective f b
    rw [← map_mul, realizationRangeMap_apply f g h,
      realizationRangeMap_apply f g h, realizationRangeMap_apply f g h, map_mul]
  commutes' := by
    intro c
    rw [← f.rangeRestrict.commutes]
    change realizationRangeMap f g (f.rangeRestrict (algebraMap ℂ P c)) = _
    rw [realizationRangeMap_apply f g h]
    exact g.rangeRestrict.commutes c
  map_star' := by
    intro a
    obtain ⟨p, rfl⟩ := realization_range_surjective f a
    rw [← map_star, realizationRangeMap_apply f g h,
      realizationRangeMap_apply f g h, map_star]

theorem realizationRangeHom_apply (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q → g p = g q) (p : P) :
    realizationRangeHom f g h (f.rangeRestrict p) = g.rangeRestrict p :=
  realizationRangeMap_apply f g h p

theorem realizationRangeHom_bijective (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q ↔ g p = g q) :
    Function.Bijective (realizationRangeHom f g (fun p q => (h p q).mp)) := by
  constructor
  · intro a b hab
    obtain ⟨p, rfl⟩ := realization_range_surjective f a
    obtain ⟨q, rfl⟩ := realization_range_surjective f b
    rw [realizationRangeHom_apply, realizationRangeHom_apply] at hab
    exact Subtype.ext ((h p q).mpr (congrArg Subtype.val hab))
  · intro b
    obtain ⟨p, rfl⟩ := realization_range_surjective g b
    exact ⟨f.rangeRestrict p, realizationRangeHom_apply _ _ _ _⟩

/-- The algebraic image equivalence determined by equality of all relations. -/
noncomputable def realizationRangeEquiv (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q ↔ g p = g q) : f.range ≃⋆ₐ[ℂ] g.range :=
  StarAlgEquiv.ofBijective (realizationRangeHom f g (fun p q => (h p q).mp))
    (realizationRangeHom_bijective f g h)

theorem realizationRangeEquiv_apply (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q ↔ g p = g q) (p : P) :
    realizationRangeEquiv f g h (f.rangeRestrict p) = g.rangeRestrict p :=
  realizationRangeHom_apply f g (fun p q => (h p q).mp) p

/-- Faithfulness and equal square moments suffice for algebraic comparison. -/
noncomputable def faithfulRealizationEquiv
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (hφ : ∀ a, φ (star a * a) = 0 ↔ a = 0)
    (hψ : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (hm : ∀ p, φ (f (star p * p)) = ψ (g (star p * p))) :
    f.range ≃⋆ₐ[ℂ] g.range :=
  realizationRangeEquiv f g (faithful_realization_relations f g φ ψ hφ hψ hm)

theorem faithfulRealizationEquiv_apply
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (hφ : ∀ a, φ (star a * a) = 0 ↔ a = 0)
    (hψ : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (hm : ∀ p, φ (f (star p * p)) = ψ (g (star p * p))) (p : P) :
    faithfulRealizationEquiv f g φ ψ hφ hψ hm (f.rangeRestrict p) =
      g.rangeRestrict p :=
  realizationRangeEquiv_apply _ _ _ _

theorem realizationRangeEquiv_preserves_functional
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q ↔ g p = g q)
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (hm : ∀ p, φ (f p) = ψ (g p)) (a : f.range) :
    ψ (realizationRangeEquiv f g h a : B) = φ (a : A) := by
  obtain ⟨p, rfl⟩ := realization_range_surjective f a
  rw [realizationRangeEquiv_apply]
  exact (hm p).symm

/-- The comparison identifies the algebraic GNS inner products. -/
theorem realizationRangeEquiv_preserves_pairing
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q ↔ g p = g q)
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ)
    (hm : ∀ p, φ (f p) = ψ (g p)) (a b : f.range) :
    ψ (star (realizationRangeEquiv f g h a : B) *
      (realizationRangeEquiv f g h b : B)) = φ (star (a : A) * (b : A)) := by
  simpa only [map_mul, map_star] using
    realizationRangeEquiv_preserves_functional f g h φ ψ hm (star a * b)

/-- Intertwining polynomial evaluation uniquely determines the comparison. -/
theorem realizationRangeHom_unique
    (f : P →⋆ₐ[ℂ] A) (g : P →⋆ₐ[ℂ] B)
    (h : ∀ p q, f p = f q → g p = g q)
    (e : f.range →⋆ₐ[ℂ] g.range)
    (he : ∀ p, e (f.rangeRestrict p) = g.rangeRestrict p) :
    e = realizationRangeHom f g h := by
  apply StarAlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := realization_range_surjective f a
  rw [he, realizationRangeHom_apply]

end CStarAbsorption
