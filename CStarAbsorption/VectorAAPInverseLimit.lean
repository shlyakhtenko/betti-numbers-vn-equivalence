import CStarAbsorption.VectorAAPStep
import CStarAbsorption.VectorStateHomNormal

/-! Inverse automorphisms converge to the inverse of a surjective source limit. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vectorStateEquiv_inverse_error
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (α : M ≃⋆ₐ[ℂ] M)
    (ht : ∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω)) (x b : M) :
    ‖((α.symm x).val - b.val) Ω‖ = ‖(x.val - (α b).val) Ω‖ := by
  simpa only [map_sub, StarAlgEquiv.apply_symm_apply] using
    (vectorStateEquiv_norm M Ω α ht (α.symm x - b)).symm

theorem vectorStateEquiv_inverse_tendsto
    (M P : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Ω : H)
    (Φ : P ≃⋆ₐ[ℂ] M) (α : ℕ → M ≃⋆ₐ[ℂ] M)
    (ht : ∀ n a, inner ℂ Ω ((α n a).val Ω) = inner ℂ Ω (a.val Ω))
    (hc : ∀ b : P, Tendsto (fun n => ((α n) (StarSubalgebra.inclusion hPM b)).val Ω)
      atTop (𝓝 ((Φ b).val Ω))) (x : M) :
    Tendsto (fun n => ((α n).symm x).val Ω) atTop (𝓝 ((Φ.symm x).val Ω)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (n : ℕ) := vectorStateEquiv_inverse_error M Ω (α n) (ht n) x
    (StarSubalgebra.inclusion hPM (Φ.symm x))
  simp only [ContinuousLinearMap.sub_apply] at he
  have hl : Tendsto (fun n => ‖x.val Ω -
      ((α n) (StarSubalgebra.inclusion hPM (Φ.symm x))).val Ω‖) atTop (𝓝 0) := by
    simpa only [StarAlgEquiv.apply_symm_apply, norm_sub_rev] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hc (Φ.symm x)))
  exact hl.congr (fun n => (he n).symm)

noncomputable def vectorInverseEndomorphism
    (M P : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Φ : P ≃⋆ₐ[ℂ] M) :
    M →⋆ₐ[ℂ] M :=
  (StarSubalgebra.inclusion hPM).comp (Φ.symm : M →⋆ₐ[ℂ] P)

theorem vectorInverseEndomorphism_range
    (M P : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Φ : P ≃⋆ₐ[ℂ] M) :
    Set.range (vectorInverseEndomorphism M P hPM Φ) = {x : M | x.val ∈ P} := by
  exact Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ (Φ.symm y).property,
    fun hx => ⟨Φ ⟨x.val, hx⟩,
      congrArg (StarSubalgebra.inclusion hPM) (Φ.symm_apply_apply ⟨x.val, hx⟩)⟩⟩

theorem vectorInverseEndomorphism_trace
    (M P : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Ω : H) (Φ : P ≃⋆ₐ[ℂ] M)
    (ht : ∀ a, inner ℂ Ω ((Φ a).val Ω) = inner ℂ Ω (a.val Ω)) (x : M) :
    inner ℂ Ω ((vectorInverseEndomorphism M P hPM Φ x).val Ω) = inner ℂ Ω (x.val Ω) := by
  simpa only [StarAlgEquiv.apply_symm_apply] using (ht (Φ.symm x)).symm

theorem vectorStateEquiv_symm_trace
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (α : M ≃⋆ₐ[ℂ] M)
    (ht : ∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω)) (x : M) :
    inner ℂ Ω ((α.symm x).val Ω) = inner ℂ Ω (x.val Ω) := by
  simpa only [StarAlgEquiv.apply_symm_apply] using (ht (α.symm x)).symm

theorem vectorInverseEndomorphism_preserves_positive_isLUB
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (M : VonNeumannAlgebra H) (P : StarSubalgebra ℂ (H →L[ℂ] H))
    (hPM : P ≤ M.toStarSubalgebra) (Ω : H) (Φ : P ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hsep : ∀ R : H →L[ℂ] H, R ∈ M → R Ω = 0 → R = 0)
    (ht : ∀ a, inner ℂ Ω ((Φ a).val Ω) = inner ℂ Ω (a.val Ω))
    (T : I → M.toStarSubalgebra) (S : M.toStarSubalgebra)
    (hpos : ∀ i, 0 ≤ T i) (hmono : Monotone T) (hS : IsLUB (Set.range T) S) :
    IsLUB (Set.range (fun i => (vectorInverseEndomorphism M.toStarSubalgebra P hPM Φ (T i)).val))
      (vectorInverseEndomorphism M.toStarSubalgebra P hPM Φ S).val := by
  exact vectorStateHom_preserves_positive_isLUB M M Ω Ω
    (M.toStarSubalgebra.subtype.comp (vectorInverseEndomorphism M.toStarSubalgebra P hPM Φ))
    (fun a => (vectorInverseEndomorphism M.toStarSubalgebra P hPM Φ a).property)
    hsep (vectorInverseEndomorphism_trace M.toStarSubalgebra P hPM Ω Φ ht) T S hpos hmono hS

end CStarAbsorption
