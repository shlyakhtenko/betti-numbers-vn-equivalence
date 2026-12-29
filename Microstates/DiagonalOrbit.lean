import Microstates.DiagonalNoise
import Microstates.DiagonalRank
import Microstates.RangeTrace

namespace Microstates.DiagonalOrbit
open Complementation MatrixTrace Reducing DiagonalNoise TracialAction RightAction
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m : ℕ} (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))
  (u : G →* A) (S : Fin m → A)
  (L : PiLp 2 (fun _ : Fin m => GroupHilbert G) →ₗᵢ[ℂ] φ.GNS)
  (hL : ∀ i, L (basic i) = orbit φ u S i)

local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

def act (g : G) := (op φ ht (u g)).comp (φ.gnsStarAlgHom (u g⁻¹))

theorem shift (i : Fin m) (h g : G) :
    diag (rightRegularOperator g⁻¹) (basic (i,h)) = basic (i,h*g) := by
  unfold basic
  rw [diag_single]
  change (PiLp.single 2 i (rightRegular g⁻¹ (groupDelta h)) : W) = _
  rw [rightRegular_delta, inv_inv]

include hL in
theorem equivariant (g : G) (x : W) :
    L (diag (rightRegularOperator g⁻¹) x) = act φ ht u g (L x) := by
  have e : L.toContinuousLinearMap.comp (RangeTrace.diagMap (Fin m) (rightRegularOperator g⁻¹)) =
      (act φ ht u g).comp L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (MatrixLimit.dense_basis (Fin m) G)
    rintro _ ⟨i,h,rfl⟩
    change L (diag (rightRegularOperator g⁻¹) (basic (i,h))) = act φ ht u g (L (basic (i,h)))
    rw [shift, hL, hL]
    simp only [act, orbit, ContinuousLinearMap.comp_apply, left, op_embed,
      mul_inv_rev, map_mul, mul_assoc]
  exact DFunLike.congr_fun e x

include hL in
theorem lower (M : W →L[ℂ] W) (hm : InAlgebra M) (ha : 0 ≤ M)
    (K : Submodule ℂ φ.GNS) [K.HasOrthogonalProjection]
    (hmem : ∀ i, L (M (basic (i,1))) ∈ K)
    (stable : ∀ g x, x ∈ K → act φ ht u g x ∈ K) :
    Rank.rank M ≤ ∑ i, ‖K.starProjection (embed φ (S i))‖ ^ 2 := by
  have inc (i : Fin m) (g : G) : L (M (basic (i,g))) ∈ K := by
    have e := (Rectangular.equivariant_iff_inAlgebra M).mpr hm _
      (rightRegularOperator_mem_groupStarCentralizer g⁻¹) (basic (i,1))
    rw [shift, one_mul] at e
    rw [e, equivariant φ ht u S L hL]
    exact stable _ _ (hmem i)
  refine (DiagonalRank.lower M L K ha inc).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  change ‖K.starProjection (L (basic (i,1)))‖ ^ 2 = _
  rw [hL]
  simp [orbit]

end
end Microstates.DiagonalOrbit
