import Microstates.FibreRoute
import Microstates.CrossedEmbedding
import CStarAbsorption.SpatialBicommutant

namespace Microstates.RegularCrossed
open Complementation CrossedEmbedding CStarAbsorption Fubini
noncomputable section
variable {G I A : Type} [Group G] [CStarAlgebra A]
  (π : A →⋆ₐ[ℂ] (GroupHilbert I →L[ℂ] GroupHilbert I))
  (α : G →* A ≃⋆ₐ[ℂ] A)
local notation "D" => Fibres G I
local notation "Op" => (Fibres G I →L[ℂ] Fibres G I)

theorem diagonal (a : A) :
    ∃ T : Op, ∀ (x : D) k, T x k = π (α k⁻¹ a) (x k) := by
  let r := ‖a‖ + 1
  have hr : 0 < r := by unfold r; positivity
  let d := fun k : G => (r⁻¹ : ℝ) • π (α k⁻¹ a)
  have h (k : G) (x : GroupHilbert I) : ‖d k x‖ ≤ ‖x‖ := by
    have le : ‖π (α k⁻¹ a)‖ ≤ r :=
      (NonUnitalStarAlgHom.norm_apply_le π _).trans
        ((NonUnitalStarAlgHom.norm_apply_le (α k⁻¹ : A →⋆ₐ[ℂ] A) a).trans
          (le_add_of_nonneg_right zero_le_one))
    refine ((d k).le_of_opNorm_le (c := 1) ?_ x).trans_eq (one_mul _)
    unfold d
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by rwa [mul_one])
  refine ⟨r • FibreRoute.route (Equiv.refl G) d h,fun x k => ?_⟩
  change r • (r⁻¹ • π (α k⁻¹ a) (x k)) = _
  exact smul_inv_smul₀ hr.ne' _

def generators : Set Op := Set.range (shiftOp I (G := G)) ∪
  {T | ∃ a : A, ∀ (x : D) k, T x k = π (α k⁻¹ a) (x k)}

def product := operatorBicommutant (StarAlgebra.adjoin ℂ (generators π α))

theorem contains : Contains π α (product π α) := by
  have sub : generators π α ⊆ (product π α : Set Op) := by
    intro T h
    unfold product
    rw [operatorBicommutant_coe]
    intro U hu
    exact (hu T (StarAlgebra.subset_adjoin ℂ _ h)).symm
  refine ⟨fun g => sub (Or.inl ⟨g,rfl⟩),fun a => ?_⟩
  obtain ⟨T,h⟩ := diagonal π α a
  exact ⟨T,sub (Or.inr ⟨a,h⟩),h⟩

def Embeds [DecidableEq I] (i : I) (V : G → A) : Prop :=
  ∃ Φ : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] (product π α).toStarSubalgebra,
    Function.Injective Φ ∧
    (∀ g : G, ∀ (x : D) k,
      (Φ ⟨leftRegularOperator g,leftRegularOperator_mem_groupVonNeumann g⟩).val x k =
        π (α k⁻¹ (V g)) (x (g⁻¹*k))) ∧
    ∀ T, inner ℂ (vacuumVector G i) ((Φ T).val (vacuumVector G i)) = T.val (groupDelta 1) 1

theorem embedding [DecidableEq I] (i : I) (V : G → A) (hu : ∀ g, V g ∈ unitary A)
    (hv : ∀ g h, V (g*h) = V g * α g (V h)) : Embeds π α i V :=
  CrossedEmbedding.exists_embedding π α hu hv i (contains π α)

end
end Microstates.RegularCrossed
