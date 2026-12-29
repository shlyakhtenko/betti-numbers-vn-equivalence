import Microstates.AlgebraGenerators
import Microstates.TheoremA
import Microstates.BettiIso
import Microstates.RandomTree
import Microstates.BettiAgreement

/-!
# Statement audit for Sections 1–5

Section 6 (Applications) is excluded. See DEFINITION_AUDIT.md for the conventions
and the precise scope of each identification. The proofs here check that these
statements follow from the project's actual declarations.
-/
namespace Microstates.Definitions
open CStarAbsorption CanonicalTrace Complementation StageIdentification DimensionLower
  GroupDimension MicrostateProfile FreeComplements Filter Topology
open scoped ComplexOrder Microstates.ProductOrder ENNReal
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {G H : Type} [Group G] [Group H]

/-- The finite-relator condition used for the examples agrees with Mathlib. -/
theorem presentation : Examples.Presented G ↔ Group.IsFinitelyPresented G := by
  constructor
  · rintro ⟨n,q,s,hq,hs,he⟩
    exact ⟨n,q,hq,s,hs,he.symm⟩
  · rintro ⟨n,q,hq,s,hs,he⟩
    exact ⟨n,q,s,hq,hs,he.symm⟩

/-- Reduced regular cohomology, with convergence on finite sets. -/
theorem vanishing : RestrictionBetti.beta G = 0 ↔
    ∀ c : G → GroupHilbert G, (∀ g h, c (g*h) = c g + leftRegular g (c h)) →
      ∀ s : Set G, s.Finite → ∀ ε : ℝ, 0 < ε → ∃ ξ : GroupHilbert G,
        ∀ g ∈ s, ‖c g - (leftRegular g ξ - ξ)‖ < ε :=
  RestrictionBetti.vanishing

theorem agreement [Group.FG G] :
    RestrictionBetti.beta G = ENNReal.ofReal (Betti.betaOne G) :=
  BettiAgreement.agrees G

section A
variable [Group.FG G] [Group.FG H]
  [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H]

/-- Stable isomorphism uses the commutants of amplified right translations.
Neither isomorphism is required to preserve a specified trace. -/
theorem theoremA (s : Sofic.IsSofic G) (t : Sofic.IsSofic H)
    (e : Nonempty (Alg G ≃⋆ₐ[ℂ] Alg H) ∨
      Nonempty (Stabilization.Stable G ≃⋆ₐ[ℂ] Stabilization.Stable H)) :
    Betti.betaOne G = 0 ↔ Betti.betaOne H = 0 := by
  rcases e with f | f
  · exact BettiIso.invariant s t (Classical.choice f)
  · exact TheoremA.invariant s t f

/-- The two packing criteria proved for the group algebras of Theorem A. -/
theorem packing [Infinite G] (s : Sofic.IsSofic G) :
    (Betti.betaOne G = 0 ↔ OrbitInvariant.FiniteOrbit (state G).positiveMap) ∧
    (Betti.betaOne G = 0 ↔ ∀ {n : ℕ} (Y : Fin n → Alg G),
      (∀ i, IsSelfAdjoint (Y i)) → OrbitInvariant.Generates (state G).positiveMap Y →
      ∃ B : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        Jung.packing (state G).positiveMap.toLinearMap Y r ≤ |Real.log r| + B) :=
  ⟨TheoremA.criterion s,TheoremA.generators s⟩
end A

/-- Shared conclusions of Theorem B. The isomorphism preserves the canonical trace.
Treeability means the existence of an invariant random spanning tree. -/
def Example (D : Type) [Group D] : Prop :=
  Countable D ∧ (∀ g : D, g ≠ 1 → (Set.range (fun x : D => x*g*x⁻¹)).Infinite) ∧
  (∃ e : Alg D ≃⋆ₐ[ℂ] Alg (FreeGroup (Fin 2)),
    ∀ a, groupVectorFunctional (e a).val = groupVectorFunctional a.val) ∧
  LocalModels.LEF D ∧ Sofic.IsSofic D ∧ RestrictionBetti.beta D = 0 ∧
  ¬ RandomTree.Treeable D

theorem theoremB :
    ∃ (Λ Γ : Type) (_ : Group Λ) (_ : Group Γ), Example Λ ∧ Example Γ ∧
      Group.FG Λ ∧ ¬ Group.IsFinitelyPresented Λ ∧
      ∃ A : ℕ → Subgroup Γ, StrictMono A ∧ (⋃ n, (A n : Set Γ)) = Set.univ ∧
        ∀ n, Group.FG (A n) ∧ ∃ H : Subgroup (A n), H.FiniteIndex ∧
          ∃ I : Type, Nonempty (FreeGroup I ≃* H) := by
  obtain ⟨Λ,Γ,l,g,⟨hl,hg,fg,np,ex⟩,bl,bg,tl,tg⟩ := RandomTree.numerical
  have pack (D : Type) [Group D] (h : Examples.Common D)
      (b : RestrictionBetti.beta D = 0) (t : ¬ RandomTree.Treeable D) : Example D := by
    obtain ⟨e⟩ := h.factor
    exact ⟨h.countable,h.icc,⟨e.e,e.trace⟩,h.lef,h.sofic,b,t⟩
  exact ⟨Λ,Γ,l,g,pack Λ hl bl tl,pack Γ hg bg tg,fg,mt presentation.mpr np,ex⟩

open MatrixTower QuotientLift AlgebraGenerators

/-- Theorem C for any finite self-adjoint algebraic generating tuple of ℂG.
The tracial quotient hypothesis is spelled out, including the matrix tower. -/
theorem theoremC [DecidableEq G] [Infinite G] [Group.FG G] [Group.IsFinitelyPresented G]
    {R U : Type} [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R] {τ : R →ₚ[ℂ] ℂ}
    (D : Tower τ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (p : Seq R →⋆ₐ[ℂ] U) (hp : Function.Surjective p)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (p z))))
    (π : Alg G →⋆ₐ[ℂ] U) (hπ : ∀ a, σ (π a) = groupVectorFunctional a.val)
    {n : ℕ} (Y : Fin n → Alg G) (hy : ∀ i, IsSelfAdjoint (Y i))
    (gen : (Algebra.adjoin ℂ (Set.range Y)).toSubmodule =
      Submodule.span ℂ (Set.range (GroupDimension.left G))) :
    ∃ a : Approximable (tau G) Y (Jung.cutoff Y),
      Jung.deltaZero (tau G) Y a = AlgebraGenerators.delta G ∧
      AlgebraGenerators.delta G = 1 + Betti.betaOne G := by
  obtain ⟨m,q,hq,sym⟩ := SymmetricGenerators.exists_tuple G
  exact AlgebraGenerators.arbitrary q hq sym
    (GroupDimension.of_embedding q D tr f p hp σ hu π hπ) ⟨hy,gen⟩

end
end Microstates.Definitions
