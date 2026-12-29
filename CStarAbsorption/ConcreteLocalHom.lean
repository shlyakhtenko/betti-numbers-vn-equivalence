import CStarAbsorption.ConcreteLocalSeries
import CStarAbsorption.SeriesMultiplicativity

/-! # The local star homomorphism for the concrete descended derivation -/
namespace CStarAbsorption
open Complementation
variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

noncomputable def concreteCoreLocalHom (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) :
    ConcreteExtensionCore G ρ →⋆ₐ[ℂ] extensionAlgebra G :=
  ambientDerivationSeriesStarAlgHom (concreteCoreDerivation G ρ δ ξ hreal hconj)
    (concreteCoreDerivation_leibniz G ρ δ ξ hreal hconj)
    (concreteCoreDerivation_star G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ)
    (fun _ _ => rfl) rfl (concreteCoreIsometry_star G ρ) t h

theorem concreteCoreLocalHom_trace (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (a : ConcreteExtensionCore G ρ) :
    extensionState G (concreteCoreLocalHom G ρ δ ξ hreal hconj t h a) = concreteCoreTrace G ρ a := by
  apply ambientDerivationSeries_trace (concreteCoreDerivation G ρ δ ξ hreal hconj)
    (concreteCoreIsometry G ρ) (extensionState G) ?_ (t : ℂ) a (h a)
  intro b
  exact concreteCoreDerivation_divergence G ρ δ ξ hreal hconj b

theorem concreteCoreLocalHom_square_moments (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (a : ConcreteExtensionCore G ρ) (n : ℕ) :
    extensionState G ((star (concreteCoreLocalHom G ρ δ ξ hreal hconj t h a) *
      concreteCoreLocalHom G ρ δ ξ hreal hconj t h a) ^ n) =
      concreteCoreTrace G ρ ((star a * a) ^ n) := by
  simpa only [map_pow, map_mul, map_star] using
    concreteCoreLocalHom_trace G ρ δ ξ hreal hconj t h ((star a * a) ^ n)

theorem concreteCoreLocalHom_injective (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖)) :
    Function.Injective (concreteCoreLocalHom G ρ δ ξ hreal hconj t h) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply concreteCoreTrace_faithful G ρ (a - b)
  rw [← concreteCoreLocalHom_trace G ρ δ ξ hreal hconj t h,
    map_mul, map_star, map_sub, hab, sub_self, star_zero, mul_zero, map_zero]

theorem concreteCoreDerivation_commonRadius (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ s = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ConcreteExtensionCore G ρ, ∀ z : ℂ, ‖z‖ < r →
      Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) •
        (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖) := by
  letI := listHilbert_nontrivial G
  exact existsFiniteSetGenerated_derivation_normSeries
    (B := ConcreteExtensionCore G ρ)
    (concreteCore_finitely_generated G ρ s hs hgen)
    (concreteCoreDerivation G ρ δ ξ hreal hconj)
    (concreteCoreDerivation_leibniz G ρ δ ξ hreal hconj)

theorem concreteCoreLocalHom_fixed (t : ℝ)
    (h : ∀ a, Summable (fun j => ‖((t : ℂ) ^ j / (j.factorial : ℂ)) •
      (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))
    (a : ConcreteExtensionCore G ρ)
    (ha : concreteCoreDerivation G ρ δ ξ hreal hconj a = 0) :
    concreteCoreLocalHom G ρ δ ξ hreal hconj t h a = concreteCoreIsometry G ρ a :=
  ambientDerivationSeries_fixed (concreteCoreDerivation G ρ δ ξ hreal hconj)
    (concreteCoreIsometry G ρ) a ha (t : ℂ)

theorem concreteCoreLocalHom_exists (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ s = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r →
      ∃ f : ConcreteExtensionCore G ρ →⋆ₐ[ℂ] extensionAlgebra G,
        Function.Injective f ∧ (∀ a, extensionState G (f a) = concreteCoreTrace G ρ a) ∧
        ∀ a, f a = ambientDerivationSeries (concreteCoreDerivation G ρ δ ξ hreal hconj)
          (concreteCoreIsometry G ρ) (t : ℂ) a := by
  obtain ⟨r, hr, hsum⟩ := concreteCoreDerivation_commonRadius G ρ δ ξ hreal hconj s hs hgen
  refine ⟨r, hr, ?_⟩
  intro t ht
  have hz : ‖(t : ℂ)‖ < r := by simpa using ht
  let h := fun a => hsum a (t : ℂ) hz
  exact ⟨concreteCoreLocalHom G ρ δ ξ hreal hconj t h,
    concreteCoreLocalHom_injective G ρ δ ξ hreal hconj t h,
    concreteCoreLocalHom_trace G ρ δ ξ hreal hconj t h, fun _ => rfl⟩

end CStarAbsorption
