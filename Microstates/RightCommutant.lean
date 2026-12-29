import Complementation.Operator.GroupCommutation

/-!
# The group von Neumann algebra as the commutant of right translations

Expand each matrix coefficient of a product in the delta basis. For operators
commuting respectively with right and left translations, changing the summation
index from k to h k⁻¹ g exchanges the two products. This works for arbitrary
discrete groups.
-/

namespace Microstates.RightCommutant

open Complementation

variable {G : Type*}
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

/-- Expansion of one matrix coefficient, including summability. -/
theorem hasSum_mul (A B : Op) (g h : G) :
    HasSum (fun k : G ↦ B (groupDelta g) k * A (groupDelta k) h)
      ((A * B) (groupDelta g) h) := by
  have hs := (innerSL ℂ (groupDelta h)).hasSum
    (A.hasSum (groupHilbert_hasSum (B (groupDelta g))))
  simpa only [innerSL_apply_apply, map_smul, inner_smul_right, groupDelta_inner,
    ContinuousLinearMap.mul_apply] using hs

variable [Group G] {A B : GroupHilbert G →L[ℂ] GroupHilbert G}

/-- An operator commuting with right translations is determined by its first column. -/
theorem apply_delta_of_right (hA : ∀ g : G, A * rightRegularOperator g = rightRegularOperator g * A)
    (g h : G) : A (groupDelta g) h = A (groupDelta (1 : G)) (h * g⁻¹) := by
  have ha : A (rightRegular g⁻¹ (groupDelta (1 : G))) = rightRegular g⁻¹ (A (groupDelta (1 : G))) :=
    DFunLike.congr_fun (hA g⁻¹) (groupDelta (1 : G))
  rw [rightRegular_delta, inv_inv, one_mul] at ha
  rw [ha, rightRegular_apply]

/-- The corresponding formula for an operator commuting with left translations. -/
theorem apply_delta_of_left (hB : ∀ g : G, leftRegularOperator g * B = B * leftRegularOperator g)
    (g h : G) : B (groupDelta g) h = B (groupDelta (1 : G)) (g⁻¹ * h) := by
  have hb : B (leftRegular g (groupDelta (1 : G))) = leftRegular g (B (groupDelta (1 : G))) :=
    DFunLike.congr_fun (hB g).symm (groupDelta (1 : G))
  rw [leftRegular_delta, mul_one] at hb
  rw [hb, leftRegular_apply]

/-- The two commutants commute, by reindexing the coefficient expansion. -/
theorem commute (hA : ∀ g : G, A * rightRegularOperator g = rightRegularOperator g * A)
    (hB : ∀ g : G, leftRegularOperator g * B = B * leftRegularOperator g) : A * B = B * A := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
  rintro _ ⟨g, rfl⟩
  apply lp.ext
  funext h
  rw [← (hasSum_mul A B g h).tsum_eq, ← (hasSum_mul B A g h).tsum_eq]
  let e := (Equiv.inv G).trans ((Equiv.mulLeft h).trans (Equiv.mulRight g))
  rw [← e.tsum_eq (fun k : G ↦ A (groupDelta g) k * B (groupDelta k) h)]
  apply tsum_congr
  intro k
  have he : e k = h * k⁻¹ * g := rfl
  rw [he, apply_delta_of_left hB, apply_delta_of_right hA, apply_delta_of_right hA g,
    apply_delta_of_left hB (h * k⁻¹ * g), mul_inv_cancel_right]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, mul_comm]

/-- A bounded operator commuting with all right translations belongs to L(G). -/
theorem mem (hA : ∀ g : G, A * rightRegularOperator g = rightRegularOperator g * A) :
    A ∈ groupVonNeumannAlgebra G := by
  change A ∈ (groupVonNeumannAlgebra G : Set Op)
  rw [groupVonNeumannAlgebra_coe]
  intro B hB
  exact (commute hA (fun g ↦ hB _ (leftRegularOperator_mem_groupStarAlgebra g))).symm

theorem mem_iff : A ∈ groupVonNeumannAlgebra G ↔
    ∀ g : G, A * rightRegularOperator g = rightRegularOperator g * A :=
  ⟨groupVonNeumann_commutes_right, mem⟩

/-- The pointwise version avoids converting between the two operator types. -/
theorem mem_of_apply (hA : ∀ (g : G) (x : GroupHilbert G),
    A (rightRegular g x) = rightRegular g (A x)) : A ∈ groupVonNeumannAlgebra G :=
  mem (fun g ↦ ContinuousLinearMap.ext (hA g))

/-- It suffices to check the translates of the identity column. -/
theorem mem_iff_delta : A ∈ groupVonNeumannAlgebra G ↔
    ∀ g : G, A (groupDelta g) = rightRegular g⁻¹ (A (groupDelta (1 : G))) := by
  refine ⟨groupVonNeumann_apply_delta, fun ha ↦ mem fun g ↦ ?_⟩
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
  rintro _ ⟨h, rfl⟩
  change A (rightRegular g (groupDelta h)) = rightRegular g (A (groupDelta h))
  rw [rightRegular_delta, ha, ha h, mul_inv_rev, inv_inv, rightRegular_mul]

theorem eq_centralizer (G : Type*) [Group G] :
    (groupVonNeumannAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) =
      Set.centralizer (Set.range (rightRegularOperator (G := G))) := by
  ext T
  constructor
  · rintro h _ ⟨g, rfl⟩
    exact (groupVonNeumann_commutes_right h g).symm
  · intro h
    exact mem (fun g ↦ (h _ (Set.mem_range_self g)).symm)

end Microstates.RightCommutant
