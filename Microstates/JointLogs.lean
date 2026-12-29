import Microstates.JointRelative
import Microstates.LogCore
import CStarAbsorption.TraceSubalgebraGNS

namespace Microstates.JointLogs
open LogCore JointRelative FactorStep CanonicalTrace NielsenShear CStarAbsorption Complementation
  LocalWords FreeConjugation NormedSpace ThreeSteps
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder

theorem restrictFree {A : Type*} [CStarAlgebra A] (τ : A →ₗ[ℂ] ℂ)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ B) (C : StarSubalgebra ℂ A) :
    Free (τ.comp C.subtype.toLinearMap) (fun j => (B j).comap C.subtype) := by
  intro i x h
  apply hf (i := i) (x := x.val)
  induction h with
  | single a b => exact .single a b
  | cons a b c _ ih => exact .cons a b c ih

theorem exp_sub {A : Type*} [CStarAlgebra A] (C : StarSubalgebra ℂ A)
    [IsClosed (C : Set A)] (x : C) :
    C.subtype (exp x) = exp (x : A) :=
  map_exp_of_mem_ball (𝕂 := ℂ) C.subtype continuous_subtype_val x
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)

theorem inv_unit {A D : Type*} [CStarAlgebra A] [Group D] (v : D →* unitary A) (g : D) :
    star (v g).val = (v g⁻¹).val := by rw [map_inv]; rfl

local instance : IsClosed (M : Set (GroupHilbert (Joint G) →L[ℂ] GroupHilbert (Joint G))) :=
  vonNeumann_norm_isClosed _
local instance : StarOrderedRing M := vonNeumannStarOrderedRing (groupVonNeumannAlgebra (Joint G))
local notation "σ" => state (Joint G)

def groupMap : G →* M := (unitary M).subtype.comp rep

theorem inverse (g : G) : star (groupMap g) = groupMap g⁻¹ :=
  inv_unit rep g

theorem centered (g : G) (h : g ≠ 1) : (σ).positiveMap (groupMap g) = 0 := by
  have he : (Monoid.Coprod.inl g : Joint G) ≠ 1 := fun e =>
    h (Monoid.Coprod.inl_injective (e.trans (map_one _).symm))
  exact groupVectorFunctional_regular_of_ne he

set_option maxHeartbeats 2500000 in
theorem approximate (B : Option Unit → StarSubalgebra ℂ M)
    (hf : Free (σ).positiveMap.toLinearMap B) (hm : ∀ g, old g ∈ B none)
    (s : Fin 3 → M) (hs : ∀ j, s j ∈ B (some ()))
    (ts : ∀ j, (σ).positiveMap (s j) = 0) (sk : ∀ j, star (s j) = -s j)
    (hn : ∀ j, exp (s j) = new j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → WordAssembly.Letters) (φ : N ≃⋆ₐ[ℂ] M), (∀ a, (σ).positiveMap (φ a) = (σ).positiveMap a.val) ∧
      (∀ a : N, a.val ∈ Q → φ a = a.val) ∧
      (∀ j, gap σ (φ ⟨old (StageModel.letter family j),contains _⟩)
        (old (StageModel.letter family j)) < ε) ∧
      ∀ j, gap σ (φ ⟨old (WordAssembly.embed (w j)),contains _⟩) (new j) < ε := by
  let C := closed groupMap s
  letI : StarOrderedRing C := closedSubalgebraStarOrderedRing C
  let τ := subalgebraTracialState σ C
  let u := liftUnits groupMap s
  let z := liftLogs groupMap s
  have hu (g : G) : star (u g) = u g⁻¹ := Subtype.ext (inverse g)
  have hz (j : Fin 3) : star (z j) = -z j := Subtype.ext (sk j)
  refine JointRelative.approximate τ (core u z) C.subtype (fun _ => rfl)
    (units u z) (fun g => Subtype.ext (hu g)) (fun j => (B j).comap C.subtype)
    (restrictFree _ B hf C) hm centered (LogCore.dense groupMap s)
    (logs u z) hs ts (fun j => Subtype.ext (hz j)) (generated u z hu hz)
    (fun _ => rfl) ?_ he
  intro j
  exact (exp_sub C (z j)).trans (hn j)

end
end Microstates.JointLogs
