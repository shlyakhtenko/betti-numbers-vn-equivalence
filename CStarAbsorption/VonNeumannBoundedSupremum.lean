import CStarAbsorption.VonNeumannStarOrder

/-! Internal bounded monotone suprema retain the norm bound and strong convergence. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]

theorem vonNeumann_exists_bounded_strong_lub (V : VonNeumannAlgebra H)
    (T : I → V.toStarSubalgebra) (hmono : Monotone T)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ i, ‖(T i).val‖ ≤ R) :
    ∃ S : V.toStarSubalgebra, IsLUB (Set.range T) S ∧ ‖S.val‖ ≤ R ∧
      ∀ ξ, Tendsto (fun i => (T i).val ξ) atTop (𝓝 (S.val ξ)) := by
  obtain ⟨S, hS, hlim⟩ := monotone_operator_exists_strong_lub
    (fun i => (T i).val) (fun _ _ h => hmono h) R hR hbound
  have hmem : S ∈ V := vonNeumann_strong_limit_mem V _ S atTop
    (fun i => (T i).property) hlim
  refine ⟨⟨S, hmem⟩, ?_, ?_, hlim⟩
  · exact ⟨fun b ⟨i, hi⟩ => hi ▸ hS.1 (Set.mem_range_self i),
      fun b hb => hS.2 (by
        rintro _ ⟨i, rfl⟩
        exact hb (Set.mem_range_self i))⟩
  · exact ContinuousLinearMap.opNorm_le_bound S hR (fun x =>
      le_of_tendsto (hlim x).norm (Eventually.of_forall fun i =>
        ((T i).val.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg x))))
end CStarAbsorption
