import CStarAbsorption.HaarCircleCalculus

/-! Norm-closed algebras of bounded operators preserving a closed subspace. -/
namespace CStarAbsorption

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

noncomputable def invariantOperatorAlgebra (K : Submodule ℂ H) :
    Subalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | ∀ ξ ∈ K, T ξ ∈ K}
  zero_mem' := fun _ _ => K.zero_mem
  one_mem' := fun _ h => h
  add_mem' hT hS := fun ξ hξ => K.add_mem (hT ξ hξ) (hS ξ hξ)
  mul_mem' hT hS := fun ξ hξ => hT _ (hS ξ hξ)
  algebraMap_mem' c := fun _ hξ => K.smul_mem c hξ

theorem invariantOperatorAlgebra_isClosed (K : Submodule ℂ H) (hK : IsClosed (K : Set H)) :
    IsClosed (invariantOperatorAlgebra K : Set (H →L[ℂ] H)) := by
  have he : (invariantOperatorAlgebra K : Set (H →L[ℂ] H)) =
      ⋂ ξ, ⋂ (_ : ξ ∈ K), (fun T : H →L[ℂ] H => T ξ) ⁻¹' (K : Set H) := by
    ext T
    simp [invariantOperatorAlgebra]
  rw [he]
  exact isClosed_iInter (fun ξ => isClosed_iInter (fun _ =>
    hK.preimage (ContinuousLinearMap.apply ℂ H ξ).continuous))

end CStarAbsorption
