import Microstates.NoiseKernel

namespace Microstates.NoiseFlow
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  DimensionLower GroupDimension NoiseLower FreeComplements TracialAction
  Filter Topology DiagonalNoise Laplacian CocycleEstimate
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (q : FreeGroup (Fin m) →* G)
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

def Flow (F : Finset G) : Prop :=
  ∀ c : Fin m → G → GroupHilbert G,
    (∀ j, IsRegularCocycle (c j) ∧ ∀ g h, (c j g h).im = 0) →
    weighted (cocycleMass q c) ≤ generators F →
    ∀ L : W →ₗᵢ[ℂ] (state (H G)).positiveMap.GNS,
      (∀ i, L (basic i) = orbit (state (H G)).positiveMap (image G) (fun j : Fin m => noise G j) i) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ V : G → Alg (H G),
      Twist.Law (image G) V ∧ (∀ g, V g ∈ NoiseKernel.K G) ∧
      ∀ g ∈ F, ‖embed (state (H G)).positiveMap (V g) - embed (state (H G)).positiveMap 1 - ε • (Complex.I • L (InverseVelocity.vector c g))‖ ≤ C * ε^2

variable [DecidableEq G]

theorem paths (F : Finset G) (h : Flow q F) :
    UnitaryPath.Paths (state (H G)).positiveMap (image G) q (noise G) (state (H G)).tracial F := by
  intro c hc ho L hL
  obtain ⟨C,hC,hV⟩ := h c hc ho L hL
  classical
  let good (ε : ℝ) (V : G → Alg (H G)) := Twist.Law (image G) V ∧
    (∀ g, V g ∈ NoiseKernel.K G) ∧
    ∀ g ∈ F, ‖embed (state (H G)).positiveMap (V g) - embed (state (H G)).positiveMap 1 - ε • (Complex.I • L (InverseVelocity.vector c g))‖ ≤ C * ε^2
  let v (ε : ℝ) : G →* Alg (H G) :=
    if a : ∃ V, good ε V then Twist.rep (image G) a.choose a.choose_spec.1 else image G
  refine ⟨C,v,hC,?_⟩
  filter_upwards [hV] with ε ha
  have a : ∃ V, good ε V := ha
  have he : v ε = Twist.rep (image G) a.choose a.choose_spec.1 := dif_pos a
  rw [he]
  refine ⟨Twist.adjoint _ (NoiseHost.inv G) _ _,
    NoiseKernel.trace G _ _ a.choose_spec.2.1,?_⟩
  intro g hg
  change ‖embed (state (H G)).positiveMap (a.choose g * image G g) - embed (state (H G)).positiveMap (image G g) -
    ε • (Complex.I • RightAction.op (state (H G)).positiveMap (state (H G)).tracial (image G g)
    (L (InverseVelocity.vector c g)))‖ ≤ _
  rw [Twist.error _ (NoiseHost.inv G)]
  exact a.choose_spec.2.2 g hg

theorem lower [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (sym : ∀ g ∈ F, g⁻¹ ∈ F) (hne : Admissible q) (flow : Flow q F) :
    1 + Betti.betaOne G ≤ value q hne :=
  NoiseLower.lower q hq rels pres F hF hne
    (UnitaryPath.motion (state (H G)).positiveMap (image G) q (noise G) (state (H G)).tracial
      (NoiseHost.inv G) F hF sym (paths q F flow))

end
end Microstates.NoiseFlow
