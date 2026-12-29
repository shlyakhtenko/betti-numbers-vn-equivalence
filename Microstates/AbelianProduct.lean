import Microstates.DirectSumFormula
import Microstates.BlockTrace

/-! The trace and the central group elements under the character decomposition. -/
namespace Microstates.AbelianProduct
open CStarAbsorption Complementation StageIdentification StageDensity CanonicalTrace
  Multiplicative BlockAssembly
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable (D G : Type) [CommGroup D] [Fintype D] [Group G]

def Splits : Prop :=
  ∃ φ : (AddChar (Additive D) ℂ → Alg G) ≃⋆ₐ[ℂ] Alg (D × G),
    (∀ X, groupVectorFunctional (φ X).val =
      (Fintype.card D : ℂ)⁻¹ * ∑ χ, groupVectorFunctional (X χ).val) ∧
    ∀ d g, φ (fun χ => χ (Additive.ofMul d) • (regular G g).val) =
      (regular (D × G) (d,g)).val

set_option maxHeartbeats 3000000 in
theorem split : Splits D G := by
  obtain ⟨θ,hg,hθ⟩ := DirectSlice.embed D G
  let u : Multiplicative (Additive D) →* unitary (Alg (D × G)) :=
    (regular (D × G)).comp (MonoidHom.inl D G)
  let τ := (state G).positiveMap.toLinearMap
  let σ := (state (D × G)).positiveMap.toLinearMap
  have hc (d : Additive D) (X : Alg G) :
      (u (ofAdd d)).val * θ X = θ X * (u (ofAdd d)).val :=
    DirectSumFormula.comm θ hθ d.toMul X
  have ht (d : Additive D) (X : Alg G) :
      σ ((u (ofAdd d)).val * θ X) = if d = 0 then τ X else 0 := by
    by_cases hd : d = 0
    · subst d
      rw [if_pos rfl]
      exact (DirectSumFormula.trace θ hθ 1 X).trans (if_pos rfl)
    · rw [if_neg hd]
      exact (DirectSumFormula.trace θ hθ d.toMul X).trans (if_neg (fun h => hd h))
  have span (Y : Alg (D × G)) : ∃ X : Additive D → Alg G,
      ∑ d, (u (ofAdd d)).val * θ (X d) = Y := by
    refine ⟨fun d => DirectSlice.piece Y d.toMul,?_⟩
    refine Eq.trans ?_ (DirectSumFormula.reconstruct θ hθ Y)
    exact Fintype.sum_equiv Additive.toMul _ _ (fun _ => rfl)
  have hin := BlockTrace.injective u θ τ σ ht (state G).faithful hc
  refine ⟨StarAlgEquiv.ofBijective (assemble u θ hc) ⟨hin,onto u θ hc span⟩,?_,?_⟩
  · intro X
    have h := BlockTrace.average u θ τ σ ht X
    rw [Fintype.card_congr (Additive.toMul : Additive D ≃ D)] at h
    exact h
  · intro d g
    refine (elementary u θ (Additive.ofMul d) (regular G g).val).trans ?_
    refine (congrArg (fun x : Alg (D × G) => (regular (D × G) (d,1)).val * x) (hg g)).trans ?_
    change (regular (D × G) (d,1) * regular (D × G) (1,g)).val = _
    rw [← map_mul]
    simp

end
end Microstates.AbelianProduct
