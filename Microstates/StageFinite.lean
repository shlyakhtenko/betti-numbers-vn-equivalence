import Microstates.StageModel
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index

namespace Microstates.StageFinite
open StageModel SemidirectProduct
variable {K I : Type*} [Group K] (D : I → Subgroup K)

theorem generated (H : Subgroup (Stage D)) (ha : ∀ g : K, inr g ∈ H)
    (hl : ∀ i : I, letter D i ∈ H) : H = ⊤ := by
  have e : (⊤ : Subgroup (FreeGroup (Labels D))) ≤ H.comap inl := by
    rw [← FreeGroup.closure_range_of,Subgroup.closure_le]
    rintro _ ⟨⟨i,z⟩,rfl⟩
    induction z using QuotientGroup.induction_on with
    | _ a =>
      rw [SetLike.mem_coe,Subgroup.mem_comap,conjugate]
      exact H.mul_mem (H.mul_mem (ha a) (hl i)) (ha _)
  apply top_unique
  intro x _
  rw [← inl_left_mul_inr_right x]
  exact H.mul_mem (e (Subgroup.mem_top x.left)) (ha _)

theorem fg [Finite K] [Finite I] : Group.FG (Stage D) := by
  refine Group.fg_iff.mpr ⟨Set.range (inr : K →* Stage D) ∪ Set.range (letter D),
    generated D _ ?_ ?_,(Set.finite_range _).union (Set.finite_range _)⟩
  · exact fun g => Subgroup.subset_closure (Or.inl ⟨g,rfl⟩)
  · exact fun i => Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)

theorem virtually_free [Finite K] :
    ∃ H : Subgroup (Stage D), H.Normal ∧ H.FiniteIndex ∧
      Nonempty (FreeGroup (Labels D) ≃* H) := by
  refine ⟨(rightHom : Stage D →* K).ker,inferInstance,inferInstance,?_⟩
  rw [← range_inl_eq_ker_rightHom]
  exact ⟨MonoidHom.ofInjective inl_injective⟩

theorem stages (n : ℕ) :
    Group.FG (G n) ∧ ∃ H : Subgroup (G n), H.Normal ∧ H.FiniteIndex ∧
      Nonempty (FreeGroup (Labels (subgroups n)) ≃* H) :=
  ⟨fg _,virtually_free _⟩

end Microstates.StageFinite
