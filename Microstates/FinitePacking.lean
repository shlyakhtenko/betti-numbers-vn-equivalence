import Microstates.CanonicalLower

namespace Microstates.FinitePacking
open DimensionLower GroupDimension
open Complementation FreeComplements TracialAction MatrixTrace DiagonalNoise VelocityPair
open QuadraticVariation FreeConjugation Filter Topology MicrostateProfile CartesianTuple
open Laplacian CocycleEstimate
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
variable {A G : Type} [Group G] [DecidableEq G] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) {m : ℕ} (u : G →* A)
    (q : FreeGroup (Fin m) →* G) (S : ℕ → A) (ht : ∀ a b, φ (a*b) = φ (b*a))

theorem lower [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (test : FiniteTest.HasFiniteTest q)
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hne : Admissible q)
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (hu : ∀ g, u g ∈ B none) (inv : ∀ g, star (u g) = u g⁻¹)
    (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)
    (flow : Integration φ u q S ht F) :
    1 + Betti.betaOne G ≤ value q hne := by
  have k := transfer q φ u hτ ht hfaith inv reg hne
  rw [same q φ u hτ ht hfaith inv reg hne k]
  obtain ⟨M,c,hm,ha,rank,hc,energy⟩ := KernelInequality.cocycles q hq test F hF
  have hx : ∀ i, X u q i ∈ B none := inside _ (fun i => hu (generatorsOf q i))
  obtain ⟨L,hL,pack⟩ := GroupPacking.lower φ hτ hfaith k hw ht B hf hs hx
    (symmetric _) hsall u hu inv reg (generates u inv q hq) (generatorsOf q) M hm ha
  have eq (i j : Fin m) (g : G) :
      M (basic (i,1)) j g = c j (generatorsOf q i) g⁻¹ := by
    have e := groupVonNeumann_adjoint_coefficient (hm i j) g
    rw [← Blocks.block_star, ha.isSelfAdjoint.star_eq, ← (hc j).2.1 i] at e
    rw [Blocks.block_apply] at e
    exact e.trans (Complex.conj_eq_iff_im.mpr ((hc j).2.2 _ _))
  obtain ⟨C,Y,hC,hy,law,gen⟩ := flow c (fun j => ⟨(hc j).1,(hc j).2.2⟩)
    energy L hL (fun i => M (basic (i,1))) eq
  rw [← rank]
  exact pack C Y hC hy law gen

end
end Microstates.FinitePacking
