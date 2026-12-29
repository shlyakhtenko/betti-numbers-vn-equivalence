import Microstates.CoarseRank
import Microstates.PartialPolar
import Microstates.Support

/-! Rectangular right multiplication by a matrix over the spatial tensor
product. Its Hilbert adjoint acts by the adjoint matrix from the right. -/
namespace Microstates.CoarseSupport
open CoarseIsometry CoarseAction CoarseRank ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {n m k : ℕ} {X : Fin n → A}
  (R : coarse φ X k →L[ℂ] coarse φ X m)

def rows (i : Fin k) := R (basic φ X (i,[],[]))

/-- Commutation with elementary left multiplication on the cyclic rows. -/
def RightMatrix : Prop :=
  ∀ i : Fin k, ∀ a b : List (Fin n), ∃ L : coarse φ X m →L[ℂ] coarse φ X m,
    acts a b L ∧ L (rows R i) = R (basic φ X (i,a,b))

theorem span_range (h : RightMatrix R) :
    rowSpace (rows R) = R.range.topologicalClosure := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,a,b,L,hL,rfl⟩
    obtain ⟨U,hU,e⟩ := h i a b
    rw [CoarseAction.unique hL hU,e]
    exact ⟨_,rfl⟩
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    have hs : GramEquivalence.closedSpan (basic φ X (m := k)) ≤
        (rowSpace (rows R)).comap R.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage R.continuous)
      rintro _ ⟨⟨i,a,b⟩,rfl⟩
      obtain ⟨L,hL,e⟩ := h i a b
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span (show R (basic φ X (i,a,b)) ∈ orbit (rows R) from
          ⟨i,a,b,L,hL,e⟩))
    rw [CoarseAction.dense] at hs
    rintro _ ⟨x,rfl⟩
    exact hs (Submodule.mem_top : x ∈ ⊤)

theorem support (h : RightMatrix R) :
    Support.projection (PartialPolar.modulus (adjoint (𝕜 := ℂ) (E := ↥(coarse φ X k)) (F := ↥(coarse φ X m)) R)) =
      Submodule.starProjection (𝕜 := ℂ) (E := ↥(coarse φ X m)) (rowSpace (rows R)) := by
  unfold Support.projection
  apply Submodule.starProjection_inj.mpr
  rw [PartialPolar.ker_modulus,← ContinuousLinearMap.orthogonal_range (𝕜 := ℂ) (E := ↥(coarse φ X k)) (F := ↥(coarse φ X m)) R,
    Submodule.orthogonal_orthogonal_eq_closure,span_range R h]

def rank : ℝ :=
  ∑ j : Fin m, (⟪basic φ X (j,[],[]),
    Support.projection (PartialPolar.modulus (adjoint (𝕜 := ℂ) (E := ↥(coarse φ X k)) (F := ↥(coarse φ X m)) R)) (basic φ X (j,[],[]))⟫_ℂ).re

theorem diagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : Submodule ℂ H) [p.HasOrthogonalProjection] (u : H) :
    (⟪u,p.starProjection u⟫_ℂ).re = ‖p.starProjection u‖^2 := by
  have hz := p.starProjection_inner_eq_zero u _ (p.starProjection_apply_mem u)
  rw [inner_sub_left,sub_eq_zero] at hz
  rw [hz]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem trace_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : Submodule ℂ H) [p.HasOrthogonalProjection] (u : Fin m → H)
    (Q : H →L[ℂ] H) (hq : Q = p.starProjection) :
    (∑ i, (⟪u i,Q (u i)⟫_ℂ).re) = ∑ i, ‖p.starProjection (u i)‖^2 := by
  subst Q
  exact Finset.sum_congr rfl fun i _ => diagonal p (u i)

theorem rank_eq (h : RightMatrix R) : rank R = dimension (rows R) := by
  unfold rank dimension
  rw [support R h]
  refine Finset.sum_congr rfl fun j _ => ?_
  let p := rowSpace (rows R)
  let u : coarse φ X m := basic φ X (j,[],[])
  have hz := Submodule.starProjection_inner_eq_zero (𝕜 := ℂ) (E := ↥(coarse φ X m)) (K := p) u _
    (Submodule.starProjection_apply_mem (𝕜 := ℂ) (E := ↥(coarse φ X m)) p u)
  rw [inner_sub_left,sub_eq_zero] at hz
  rw [hz]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (E := ↥(coarse φ X m))
    (Submodule.starProjection (𝕜 := ℂ) (E := ↥(coarse φ X m)) p u)

end
end Microstates.CoarseSupport
