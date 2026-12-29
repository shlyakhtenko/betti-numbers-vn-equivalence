import Microstates.DirectSlice

namespace Microstates.DirectSumFormula
open Complementation StageIdentification StageDensity CanonicalTrace DirectSlice
open scoped Classical
noncomputable section
variable {D G : Type} [Group D] [Group G]
  (θ : Alg G →⋆ₐ[ℂ] Alg (D × G))
  (hθ : ∀ X d g, column (θ X) (d,g) = if d = 1 then column X g else 0)

def unit (G : Type) [Group G] (d : D) : Alg (D × G) :=
  (regular (D × G) (d,1)).val

theorem ext {X Y : Alg G} (h : ∀ g, column X g = column Y g) : X = Y :=
  Subtype.ext (groupVonNeumann_ext X.property Y.property (lp.ext (funext h)))

include hθ

theorem coefficient (d e : D) (X : Alg G) (g : G) :
    column (unit G d * θ X) (e,g) = if e = d then column X g else 0 := by
  change column (θ X) ((d,(1 : G))⁻¹ * (e,g)) = _
  simp only [Prod.inv_mk,Prod.mk_mul_mk,inv_one,one_mul,hθ,inv_mul_eq_one,eq_comm (a := d) (b := e)]

theorem comm (d : D) (X : Alg G) : unit G d * θ X = θ X * unit G d := by
  apply ext
  rintro ⟨e,g⟩
  rw [coefficient θ hθ]
  change _ = (θ X).val (leftRegular (d,1) (groupDelta 1)) (e,g)
  rw [leftRegular_delta,mul_one,groupVonNeumann_apply_delta (θ X).property,rightRegular_apply]
  change _ = column (θ X) (e*d⁻¹,g*1⁻¹)
  symm
  refine (hθ X (e*d⁻¹) (g*1⁻¹)).trans ?_
  simp only [inv_one,mul_one,mul_inv_eq_one]

set_option maxHeartbeats 1200000 in
theorem reconstruct [Fintype D] (Y : Alg (D × G)) :
    ∑ d : D, unit G d * θ (piece Y d) = Y := by
  apply ext
  rintro ⟨e,g⟩
  rw [map_sum,lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single e]
  · rw [coefficient θ hθ,if_pos rfl,DirectSlice.read]
  · intro d _ hd
    rw [coefficient θ hθ,if_neg (Ne.symm hd)]
  · exact fun h => (h (Finset.mem_univ e)).elim

theorem trace (d : D) (X : Alg G) :
    groupVectorFunctional (unit G d * θ X).val =
      if d = 1 then groupVectorFunctional X.val else 0 := by
  simp only [groupVectorFunctional,groupDelta_inner]
  exact (coefficient θ hθ d 1 X 1).trans (by rw [eq_comm (a := (1:D)) (b := d)]; rfl)

end
end Microstates.DirectSumFormula
