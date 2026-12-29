import CStarAbsorption.FaithfulMomentNorm
import CStarAbsorption.ConcreteLocalHom

/-! # Concrete faithful-state norm detection and local isometry -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder

noncomputable abbrev extensionCStarAlgebra (G : Type) [Group G] :
    CStarAlgebra (extensionAlgebra G) where

attribute [instance] extensionCStarAlgebra

noncomputable abbrev extensionSpectralOrder (G : Type) [Group G] :
    PartialOrder (extensionAlgebra G) := CStarAlgebra.spectralOrder _

attribute [instance] extensionSpectralOrder

noncomputable abbrev extensionStarOrderedRing (G : Type) [Group G] :
    StarOrderedRing (extensionAlgebra G) := CStarAlgebra.spectralOrderedRing _

attribute [instance] extensionStarOrderedRing

noncomputable def extensionFaithfulTracialState (G : Type) [Group G] :
    FaithfulTracialState (extensionAlgebra G) where
  positiveMap := PositiveLinearMap.mk₀ (extensionState G).toLinearMap (by
    intro b hb
    obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
    apply Complex.nonneg_iff.mpr
    refine ⟨extensionState_square_nonneg a, ?_⟩
    change 0 = (vacuumFunctional (star a.val * a.val)).im
    rw [vacuumFunctional_star_mul]
    exact (inner_self_im (𝕜 := ℂ) _).symm)
  normalized := extensionState_one G
  faithful a ha := (extensionState_faithful a).mp ha
  tracial := extensionState_tracial

theorem extensionState_norm_eq_of_square_moments (G : Type) [Group G]
    (x y : extensionAlgebra G) (h : ∀ n : ℕ,
      extensionState G ((star x * x) ^ n) = extensionState G ((star y * y) ^ n)) :
    ‖x‖ = ‖y‖ := by
  letI := listHilbert_nontrivial G
  exact faithfulState_norm_eq_of_square_moments (extensionFaithfulTracialState G) x y h

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

theorem concreteCoreLocalHom_norm (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (a : ConcreteExtensionCore G ρ) :
    ‖concreteCoreLocalHom G ρ δ ξ hreal hconj t h a‖ = ‖a‖ := by
  change ‖concreteCoreLocalHom G ρ δ ξ hreal hconj t h a‖ = ‖concreteCoreIsometry G ρ a‖
  apply extensionState_norm_eq_of_square_moments G
  intro n
  exact concreteCoreLocalHom_square_moments G ρ δ ξ hreal hconj t h a n

theorem concreteCoreLocalHom_isometry (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) :
    Isometry (concreteCoreLocalHom G ρ δ ξ hreal hconj t h) := by
  intro a b
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub,
    concreteCoreLocalHom_norm G ρ δ ξ hreal hconj t h]

end CStarAbsorption
