import CStarAbsorption.SemicircularModel

/-! # Fixed-tail copies of the regular representation

These embeddings identify the regular representation on every tail sector.
The lower norm estimate alone does not yet construct the completed inclusion.
-/

namespace CStarAbsorption

open Complementation

noncomputable def tailEmbedding (G : Type*) (t : List G) :
    GroupHilbert G →ₗᵢ[ℂ] ListHilbert G :=
  ((groupDelta_orthonormal (ListWord G)).comp (fun g => (g, t))
    (fun _ _ h => congrArg Prod.fst h)).orthogonalFamily.linearIsometry

theorem tailEmbedding_delta {G : Type*} (t : List G) (g : G) :
    tailEmbedding G t (groupDelta g) = groupDelta (g, t) := by
  classical
  simp [tailEmbedding, groupDelta_eq_single, LinearIsometry.toSpanSingleton_apply]

theorem tailEmbedding_intertwines {G : Type*} [Group G] (t : List G) (g : G) :
    (listLeft G g).comp (tailEmbedding G t).toContinuousLinearMap =
      (tailEmbedding G t).toContinuousLinearMap.comp (leftRegularOperator g) := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
  rintro _ ⟨h, rfl⟩
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    tailEmbedding_delta, listLeft_delta, leftRegularOperator, leftRegular_delta,
    LinearIsometryEquiv.coe_toLinearIsometry]

theorem tailEmbedding_finite_sum {G : Type*} [Group G] (t : List G)
    (F : Finset G) (c : G → ℂ) (ξ : GroupHilbert G) :
    (∑ g ∈ F, c g • listLeft G g) (tailEmbedding G t ξ) =
      tailEmbedding G t ((∑ g ∈ F, c g • leftRegularOperator g) ξ) := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro g hg
  exact congrArg (fun z => c g • z)
    (DFunLike.congr_fun (tailEmbedding_intertwines t g) ξ)

theorem regular_sum_norm_le_list_sum {G : Type*} [Group G]
    (F : Finset G) (c : G → ℂ) :
    ‖∑ g ∈ F, c g • leftRegularOperator g‖ ≤ ‖∑ g ∈ F, c g • listLeft G g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  calc
    ‖(∑ g ∈ F, c g • leftRegularOperator g) ξ‖ =
        ‖tailEmbedding G [] ((∑ g ∈ F, c g • leftRegularOperator g) ξ)‖ :=
      ((tailEmbedding G []).norm_map _).symm
    _ = ‖(∑ g ∈ F, c g • listLeft G g) (tailEmbedding G [] ξ)‖ :=
      congrArg norm (tailEmbedding_finite_sum [] F c ξ).symm
    _ ≤ ‖∑ g ∈ F, c g • listLeft G g‖ * ‖tailEmbedding G [] ξ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖∑ g ∈ F, c g • listLeft G g‖ * ‖ξ‖ := by rw [(tailEmbedding G []).norm_map]

theorem hilbert_sq_summable {I : Type*} (ξ : GroupHilbert I) :
    Summable (fun i => ‖ξ i‖ ^ (2 : ℕ)) := by
  simpa using (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)

theorem hilbert_norm_sq {I : Type*} (ξ : GroupHilbert I) :
    ‖ξ‖ ^ (2 : ℕ) = ∑' i, ‖ξ i‖ ^ (2 : ℕ) := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) ξ

noncomputable def tailSlice {G : Type*} (ξ : ListHilbert G) (t : List G) :
    GroupHilbert G :=
  ⟨fun g => ξ (g, t), memℓp_gen (by
    simpa using (hilbert_sq_summable ξ).prod_symm.prod_factor t)⟩

theorem tailSlice_apply {G : Type*} (ξ : ListHilbert G) (t : List G) (g : G) :
    tailSlice ξ t g = ξ (g, t) := rfl

theorem tailSlice_norm_sq_summable {G : Type*} (ξ : ListHilbert G) :
    Summable (fun t => ‖tailSlice ξ t‖ ^ (2 : ℕ)) := by
  simpa only [hilbert_norm_sq, tailSlice_apply] using (hilbert_sq_summable ξ).prod_symm.prod

theorem norm_sq_eq_tail_sum {G : Type*} (ξ : ListHilbert G) :
    ‖ξ‖ ^ (2 : ℕ) = ∑' t, ‖tailSlice ξ t‖ ^ (2 : ℕ) := by
  simp only [hilbert_norm_sq, tailSlice_apply]
  exact ((Equiv.prodComm (List G) G).tsum_eq (fun w => ‖ξ w‖ ^ (2 : ℕ))).symm.trans
    (hilbert_sq_summable ξ).prod_symm.tsum_prod

theorem listLeft_apply {G : Type*} [Group G] (g : G) (ξ : ListHilbert G)
    (w : ListWord G) : listLeft G g ξ w = ξ (g⁻¹ * w.1, w.2) := rfl

theorem tailSlice_finite_sum {G : Type*} [Group G] (F : Finset G) (c : G → ℂ)
    (ξ : ListHilbert G) (t : List G) :
    tailSlice ((∑ g ∈ F, c g • listLeft G g) ξ) t =
      (∑ g ∈ F, c g • leftRegularOperator g) (tailSlice ξ t) := by
  apply lp.ext
  funext h
  simp only [tailSlice_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, lp.coeFn_sum, lp.coeFn_smul, listLeft_apply, leftRegularOperator,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    leftRegular_apply]

theorem list_sum_norm_le_regular_sum {G : Type*} [Group G]
    (F : Finset G) (c : G → ℂ) :
    ‖∑ g ∈ F, c g • listLeft G g‖ ≤ ‖∑ g ∈ F, c g • leftRegularOperator g‖ := by
  let A := ∑ g ∈ F, c g • listLeft G g
  let B := ∑ g ∈ F, c g • leftRegularOperator g
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro ξ
  have hpoint (t : List G) :
      ‖tailSlice (A ξ) t‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖tailSlice ξ t‖ ^ 2 := by
    rw [tailSlice_finite_sum]
    have h := B.le_opNorm (tailSlice ξ t)
    nlinarith [norm_nonneg (B (tailSlice ξ t)), norm_nonneg B,
      norm_nonneg (tailSlice ξ t)]
  have hs : ‖A ξ‖ ^ 2 ≤ (‖B‖ * ‖ξ‖) ^ 2 := by
    calc
      ‖A ξ‖ ^ 2 = ∑' t, ‖tailSlice (A ξ) t‖ ^ 2 := norm_sq_eq_tail_sum _
      _ ≤ ∑' t, ‖B‖ ^ 2 * ‖tailSlice ξ t‖ ^ 2 :=
        Summable.tsum_le_tsum hpoint (tailSlice_norm_sq_summable (A ξ))
          ((tailSlice_norm_sq_summable ξ).mul_left _)
      _ = ‖B‖ ^ 2 * ‖ξ‖ ^ 2 := by rw [tsum_mul_left, ← norm_sq_eq_tail_sum]
      _ = (‖B‖ * ‖ξ‖) ^ 2 := (mul_pow _ _ _).symm
  change ‖A ξ‖ ≤ ‖B‖ * ‖ξ‖
  nlinarith [norm_nonneg (A ξ), mul_nonneg (norm_nonneg B) (norm_nonneg ξ)]

theorem list_sum_norm_eq_regular_sum {G : Type*} [Group G]
    (F : Finset G) (c : G → ℂ) :
    ‖∑ g ∈ F, c g • listLeft G g‖ = ‖∑ g ∈ F, c g • leftRegularOperator g‖ :=
  le_antisymm (list_sum_norm_le_regular_sum F c) (regular_sum_norm_le_list_sum F c)

end CStarAbsorption
