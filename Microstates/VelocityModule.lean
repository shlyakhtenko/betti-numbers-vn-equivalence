import Microstates.RowOrbit

/-! The velocity bimodule is invariant under both actions of the polynomial
algebra, so the complex velocity and its right translates may be used directly. -/
namespace Microstates.VelocityModule
open TracialAction RightAction RowOrbit ComplexRows
open scoped ComplexOrder
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))
  {n m : ℕ} (X : Fin n → A) (V : Fin m → φ.GNS) (hx : ∀ i, IsSelfAdjoint (X i))

theorem op_add (a b : A) : op φ ht (a+b) = op φ ht a + op φ ht b := by
  apply ContinuousLinearMap.ext
  refine RightAction.induction φ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro c
    rw [ContinuousLinearMap.add_apply, op_embed, op_embed, op_embed, mul_add, map_add]

theorem op_scalar (c : ℂ) : op φ ht (algebraMap ℂ A c) = c • (1 : φ.GNS →L[ℂ] φ.GNS) := by
  apply ContinuousLinearMap.ext
  refine RightAction.induction φ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a
    rw [op_embed, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]

include hx in
theorem generator (j : Fin m) : V j ∈ bimodule φ ht X V := by
  rw [← row_eq φ ht X V hx]
  exact (rowsC φ X V).le_topologicalClosure (gen_mem φ ht X V j)

include hx in
theorem stable {a : A} (ha : a ∈ Algebra.adjoin ℂ (Set.range X)) :
    ∀ x ∈ bimodule φ ht X V, φ.gnsStarAlgHom a x ∈ bimodule φ ht X V ∧
      op φ ht a x ∈ bimodule φ ht X V := by
  rw [← row_eq φ ht X V hx]
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨i,rfl⟩ := h
    exact fun x h => ⟨left_mem φ ht X V i x h,right_mem φ ht X V i x h⟩
  | algebraMap c =>
    intro x h
    rw [op_scalar, show φ.gnsStarAlgHom (algebraMap ℂ A c) =
      c • (1 : φ.GNS →L[ℂ] φ.GNS) by rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one],
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    exact ⟨Submodule.smul_mem _ _ h,Submodule.smul_mem _ _ h⟩
  | add a b _ _ ha hb =>
    intro x h
    rw [op_add,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
    exact ⟨add_mem (ha x h).1 (hb x h).1,add_mem (ha x h).2 (hb x h).2⟩
  | mul a b _ _ ha hb =>
    intro x h
    rw [op_mul,map_mul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    exact ⟨(ha _ (hb x h).1).1,(hb _ (ha x h).2).2⟩

end Microstates.VelocityModule
