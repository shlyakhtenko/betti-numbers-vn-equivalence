import FreeComplements.Analysis.FiniteCoreFlowRegularity

/-!
# Actual global flow from finite polynomial-core generation

Finite generation DERIVES the common convergence radius. The resulting actual
onto C*-automorphism group preserves trace and norm, is point-norm continuous,
has every original polynomial derivative, fixes the D kernel and has exact
local exponential series. No analytic/summability or coarse-form premise is an
input to this existence theorem. Original source normal/L2 assembly is separate.
-/

namespace FreeComplements
open CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
variable (τ : FaithfulTracialState C) (S : StarSubalgebra ℂ C)
  (hS : DenseRange S.subtype) (D : S →ₗ[ℂ] S)
  (hD : ∀ a b, D (a * b) = a * D b + D a * b)
  (hstar : ∀ a, D (star a) = star (D a))
  (htrace : ∀ a, τ.positiveMap (D a : C) = 0)

include hS hD hstar htrace in
theorem finiteCoreFlow_exists
    (hfg : ∃ s : Set S, s.Finite ∧ Algebra.adjoin ℂ s = ⊤) :
    ∃ α : ℝ → (C ≃⋆ₐ[ℂ] C),
      (∀ a : C, α 0 a = a) ∧
      (∀ s t : ℝ, ∀ a : C, α (s + t) a = α s (α t a)) ∧
      (∀ t : ℝ, Isometry (α t)) ∧
      (∀ t : ℝ, ∀ a : C, τ.positiveMap (α t a) = τ.positiveMap a) ∧
      (∀ a : C, Continuous (fun t : ℝ => α t a)) ∧
      (∀ a : S, ∀ t : ℝ, HasDerivAt (fun u : ℝ => α u (a : C)) (α t (D a : C)) t) ∧
      (∀ a : S, ∀ k : ℕ, iteratedDeriv k (fun t : ℝ => α t (a : C)) =
        fun t : ℝ => α t (((D ^ k) a : S) : C)) ∧
      (∀ a : S, ∀ t : ℝ, ‖α t (a : C) - (a : C)‖ ≤ |t| * ‖D a‖) ∧
      (∀ a : S, D a = 0 → ∀ t : ℝ, α t (a : C) = (a : C)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → ∀ a : S,
        α t (a : C) = ambientDerivationSeries D (finiteCoreInclusion S) (t : ℂ) a := by
  classical
  let he := finiteCoreDerivation_commonRadius τ S hfg D hD
  let r := Classical.choose he
  have hs := Classical.choose_spec he
  let hsum := hs.2
  have hr : 0 < r := hs.1
  refine ⟨fun t => finiteCoreGlobalEquiv τ S hS D hD hstar htrace r hsum hr t,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r, hr, ?_⟩
  · intro a
    exact congrArg (fun f : C →⋆ₐ[ℂ] C => f a)
      (finiteCoreGlobalMap_zero τ S hS D hD hstar htrace r hsum hr)
  · intro s t a
    exact congrArg (fun f : C →⋆ₐ[ℂ] C => f a)
      (finiteCoreGlobalMap_add τ S hS D hD hstar htrace r hsum hr s t)
  · exact finiteCoreGlobalMap_isometry τ S hS D hD hstar htrace r hsum hr
  · exact finiteCoreGlobalMap_trace τ S hS D hD hstar htrace r hsum hr
  · exact finiteCoreGlobalMap_continuous τ S hS D hD hstar htrace r hsum hr
  · exact finiteCoreGlobalMap_hasDerivAt τ S hS D hD hstar htrace r hsum hr
  · exact finiteCoreGlobalMap_iteratedDeriv τ S hS D hD hstar htrace r hsum hr
  · exact finiteCoreGlobalMap_displacement τ S hS D hD hstar htrace r hsum hr
  · exact finiteCoreGlobalMap_fixed τ S hS D hD hstar htrace r hsum hr
  · intro t ht a
    change finiteCoreGlobalMap τ S hS D hD hstar htrace r hsum hr t (a : C) = _
    rw [finiteCoreGlobalMap_local τ S hS D hD hstar htrace r hsum hr t ht]
    exact finiteCoreRadiusMap_apply τ S hS D hD hstar htrace r hsum t ht a

end FreeComplements
