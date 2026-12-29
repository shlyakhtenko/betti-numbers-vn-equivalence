import Microstates.RestrictionRank
import Microstates.Dimension

namespace Microstates.RestrictionBoundary
open Complementation FreeComplements FiniteRestriction Coboundary MatrixTrace Reducing
noncomputable section
attribute [local instance] Dimension.boundary_hasProjection
variable {G F : Type} [Group G] [Fintype F] (q : FreeGroup F →* G)
local notation "H" => GroupHilbert G
local notation "V" => PiLp 2 (fun _ : F => H)

omit [Fintype F] in
theorem fixed [Infinite q.range] (z : H)
    (h : ∀ w, leftRegular (q w) z = z) : z = 0 := by
  apply lp.ext
  funext g
  let f := fun k : q.range => k.val * g
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (mul_right_cancel e)
  have he (k : q.range) : z (f k) = z g := by
    obtain ⟨_,w,rfl⟩ := k
    simpa [leftRegular_apply,f] using (congrArg (fun y : H => y (q w * g)) (h w)).symm
  have hs : Summable (fun _ : q.range => ‖z g‖ ^ 2) :=
    ((Regular.square_sum z).summable.comp_injective hf).congr fun k => by
      simp only [Function.comp_apply,he]
  simpa using (summable_const_iff _).mp hs

omit [Fintype F] in
theorem injective [Infinite q.range] : Function.Injective (boundary q) := by
  intro x y h
  apply sub_eq_zero.mp
  apply fixed q
  intro w
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one,leftRegular_one]
  | of i =>
    have hi := congrArg (fun v : V => v i) h
    change leftRegular (q (FreeGroup.of i)) x - x = leftRegular (q (FreeGroup.of i)) y - y at hi
    rw [map_sub,sub_eq_iff_eq_add.mp hi]
    abel
  | inv_of i ih =>
    apply (leftRegular (q (FreeGroup.of i))).injective
    rw [← leftRegular_mul,map_inv,mul_inv_cancel,leftRegular_one,ih]
  | mul a b ha hb => rw [map_mul,leftRegular_mul,hb,ha]

theorem dimension [Infinite q.range] :
    InAlgebra (closureRange q).starProjection ∧ tr (closureRange q).starProjection = 1 := by
  constructor
  · apply Reducing.block_mem
    intro T ht x hx
    change x ∈ closure (Set.range (boundary q)) at hx
    change diag T x ∈ closure (Set.range (boundary q))
    apply map_mem_closure (Rectangular.continuous_diag T) hx
    rintro _ ⟨v,rfl⟩
    exact ⟨_,intertwine q T ht v⟩
  · obtain ⟨U,hr,hU⟩ := ColumnMap.exists_polar (D := boundary q) (intertwine q) (injective q)
    rw [← coe_closureRange q] at hr
    rw [OrthogonalSplit.projection_of_isometry _ U hr]
    exact tr_isometry U hU

end
end Microstates.RestrictionBoundary
