import Microstates.CanonicalLower
import Microstates.NoiseGenerators
import Microstates.DenseGenerators

namespace Microstates.NoiseMotion
open DimensionLower CStarAbsorption MomentClosure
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
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

def Motion (F : Finset G) : Prop :=
  ∀ c : Fin m → G → GroupHilbert G,
    (∀ j, IsRegularCocycle (c j) ∧ ∀ g h, (c j g h).im = 0) →
    weighted (cocycleMass q c) ≤ generators F →
    ∀ L : W →ₗᵢ[ℂ] φ.GNS, (∀ i, L (basic i) = orbit φ u (fun j : Fin m => S j) i) →
    ∀ d : Fin m → W, (∀ i j g, d i j g = c j (generatorsOf q i) g⁻¹) →
    ∃ (C : ℝ) (Y : ℝ → Fin (m+m) → A), 0 ≤ C ∧
      quadratic φ (X u q) Y (velocity φ ht u (generatorsOf q)
        (fun i => L (d i))) C ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word (X u q) w))

omit [DecidableEq G] in
theorem integration (hq : Function.Surjective q) (inv : ∀ g, star (u g) = u g⁻¹)
    (hs : ∀ i, IsSelfAdjoint (S i)) (hφ : φ 1 = 1)
    (hf : ∀ a, φ (star a * a) = 0 → a = 0)
    (hd : ∀ B : StarSubalgebra ℂ A, (∀ g, u g ∈ close ⟨φ,hφ,hf,ht⟩ B) →
      (∀ i, S i ∈ close ⟨φ,hφ,hf,ht⟩ B) → ∀ a, a ∈ close ⟨φ,hφ,hf,ht⟩ B)
    (F : Finset G) (flow : Motion φ u q S ht F) : Integration φ u q S ht F := by
  intro c hc ho L hL d he
  obtain ⟨C,Y,hC,hy,hl⟩ := flow c hc ho L hL d he
  refine ⟨C,Y,hC,hy,hl,Eventually.of_forall fun ε j => ?_⟩
  apply DenseGenerators.full ⟨φ,hφ,hf,ht⟩ (X u q) S (CartesianTuple.symmetric _) hs
  intro B hx hS
  apply hd B _ (fun i => BoundedClosure.inc _ _ (hS i))
  intro g
  apply BoundedClosure.inc
  have inc : Algebra.adjoin ℂ (Set.range (X u q)) ≤ B.toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact hx i
  exact inc (CartesianTuple.generates u inv q hq g)

end
end Microstates.NoiseMotion
