import Microstates.CartesianError
import Microstates.InverseVelocity
import Microstates.NoiseLower

namespace Microstates.UnitaryPath
open DimensionLower Complementation FreeComplements TracialAction MatrixTrace DiagonalNoise
open QuadraticVariation Filter Topology MicrostateProfile CartesianTuple InverseVelocity
open Laplacian CocycleEstimate
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
variable {A G : Type} [Group G] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) {m : ℕ} (u : G →* A)
    (q : FreeGroup (Fin m) →* G) (S : ℕ → A) (ht : ∀ a b, φ (a*b) = φ (b*a))
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

def Paths (F : Finset G) : Prop :=
  ∀ c : Fin m → G → GroupHilbert G,
    (∀ j, IsRegularCocycle (c j) ∧ ∀ g h, (c j g h).im = 0) →
    weighted (cocycleMass q c) ≤ generators F →
    ∀ L : W →ₗᵢ[ℂ] φ.GNS, (∀ i, L (basic i) = orbit φ u (fun j : Fin m => S j) i) →
    ∃ (C : ℝ) (v : ℝ → G →* A), 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ g, star (v ε g) = v ε g⁻¹) ∧
        (∀ g, φ (v ε g) = φ (u g)) ∧
        ∀ g ∈ F, ‖embed φ (v ε g) - embed φ (u g) - ε • velocity c φ ht u L g‖ ≤ C * ε^2

theorem motion (inv : ∀ g, star (u g) = u g⁻¹) (F : Finset G)
    (hF : Set.range (generatorsOf q) = (F : Set G)) (sym : ∀ g ∈ F, g⁻¹ ∈ F)
    (flow : Paths φ u q S ht F) : NoiseMotion.Motion φ u q S ht F := by
  intro c hc ho L hL d hd
  obtain ⟨C,v,hC,hv⟩ := flow c hc ho L hL
  refine ⟨C,fun ε => X (v ε) q,hC,?_,?_⟩
  · filter_upwards [hv] with ε h j
    refine ⟨symmetric _ _,?_⟩
    have hi (i : Fin m) : generatorsOf q i ∈ F := by
      change generatorsOf q i ∈ (F : Set G)
      rw [← hF]
      exact Set.mem_range_self _
    have eq (i) : d i = vector c (generatorsOf q i) := by
      ext j g
      exact hd i j g
    rw [funext eq, ← Complex.coe_smul]
    apply CartesianError.bound
    · intro i
      rw [Complex.coe_smul]
      exact h.2.2 _ (hi i)
    · intro i
      rw [Complex.coe_smul,h.1,inv]
      have e := h.2.2 _ (sym _ (hi i))
      rw [adjoint c φ ht u (fun i : Fin m => S i) L hL (fun j => (hc j).1)] at e
      exact e
  · filter_upwards [hv] with ε h
    exact RegularMoments.law φ.toLinearMap φ.toLinearMap u (v ε) (generatorsOf q)
      inv h.1 h.2.1

end
end Microstates.UnitaryPath
