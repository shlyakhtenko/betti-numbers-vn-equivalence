import Microstates.GNSPacking

/-! The real and complex row projections agree on each self-adjoint input. -/
namespace Microstates.ComplexRows

open scoped ComplexOrder
open TracialAction PolynomialRows GNSPacking AlgebraAction PolynomialAction RealPolynomial
open Filter Topology
noncomputable section
attribute [local instance] GNSPacking.realGNS

variable {n m : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (V : Fin m → φ.GNS)

def rowsC : Submodule ℂ φ.GNS where
  carrier := Set.range fun P : List (Term n m 1) => action φ X P V 0
  zero_mem' := ⟨[],rfl⟩
  add_mem' := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact ⟨P ++ Q,action_append φ X V P Q 0⟩
  smul_mem' := by
    rintro z _ ⟨P,rfl⟩
    refine ⟨P.map fun p => {p with z := z * p.z}, ?_⟩
    change action φ X (P.map fun p => {p with z := z * p.z}) V 0 = z • action φ X P V 0
    induction P with
    | nil => simp [action]
    | cons p P ih =>
      rw [List.map_cons, action, action, ih, smul_add]
      simp [Subsingleton.elim p.i 0, mul_smul]

abbrev closedRows := (rowsC φ X V).topologicalClosure

theorem inclusion {u : φ.GNS} (h : u ∈ (rows φ X V).topologicalClosure) :
    u ∈ closedRows φ X V := by
  have hsub : (rows φ X V : Set φ.GNS) ⊆ (rowsC φ X V : Set φ.GNS) := by
    rintro _ ⟨P,_,rfl⟩
    exact ⟨P,rfl⟩
  exact closure_mono hsub h

variable (htr : ∀ a b, φ (a*b) = φ (b*a))

include htr in
theorem contract (a b : A) (ha : IsSelfAdjoint a) :
    ‖embed φ a - embed φ ((2 : ℂ)⁻¹ • (b + star b))‖ ≤ ‖embed φ a - embed φ b‖ := by
  have h : ‖embed φ a - embed φ (star b)‖ = ‖embed φ a - embed φ b‖ := by
    rw [← map_sub, ← map_sub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq, norm_sq, star_sub, ha.star_eq, star_star, star_sub, ha.star_eq, htr]
  let x := embed φ a - embed φ b
  let y := embed φ a - embed φ (star b)
  have he : embed φ a - embed φ ((2 : ℂ)⁻¹ • (b + star b)) = (2 : ℂ)⁻¹ • (x+y) := by
    rw [map_smul, map_add]
    dsimp [x,y]
    module
  rw [he, norm_smul, norm_inv, Complex.norm_ofNat]
  have hxy : ‖y‖ = ‖x‖ := h
  change (2 : ℝ)⁻¹ * ‖x+y‖ ≤ ‖x‖
  linarith [norm_add_le x y]

include htr in
theorem symm_distance {a : A} (ha : IsSelfAdjoint a) (hx : ∀ i, IsSelfAdjoint (X i))
    {u : ℝ → Fin m → A} (hu : ∀ r i, IsSelfAdjoint (u r i))
    (hv : Tendsto (fun r i => embed φ (u r i)) (𝓝[>] (0 : ℝ)) (𝓝 V))
    (P : List (Term n m 1)) :
    ‖embed φ a - action φ X (symm P) V 0‖ ≤ ‖embed φ a - action φ X P V 0‖ := by
  have ht (L : List (Term n m 1)) := (tendsto_const_nhds (x := embed φ a)).sub
    (((continuous_apply 0).comp (continuous_action φ X L)).continuousAt.tendsto.comp hv)
  apply le_of_tendsto_of_tendsto (ht (symm P)).norm (ht P).norm
  filter_upwards with r
  simp only [Function.comp_apply, action_embed φ htr, symm_apply hx (hu r)]
  exact contract φ htr a _ ha

include htr in
theorem projection_eq {a : A} (ha : IsSelfAdjoint a) (hx : ∀ i, IsSelfAdjoint (X i))
    {u : ℝ → Fin m → A} (hu : ∀ r i, IsSelfAdjoint (u r i))
    (hv : Tendsto (fun r i => embed φ (u r i)) (𝓝[>] (0 : ℝ)) (𝓝 V)) :
    (closedRows φ X V).starProjection (embed φ a) =
      (rows φ X V).topologicalClosure.starProjection (embed φ a) := by
  let v := (rows φ X V).topologicalClosure.starProjection (embed φ a)
  have hm : v ∈ closedRows φ X V := inclusion φ X V (Submodule.starProjection_apply_mem _ _)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm
  apply ((closedRows φ X V).norm_eq_iInf_iff_inner_eq_zero hm).mp
  have best {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 φ.GNS] (D : Submodule 𝕜 φ.GNS)
      (y : φ.GNS) (hy : y ∈ D) :
      (⨅ z : D, ‖embed φ a - z.val‖) ≤ ‖embed φ a - y‖ := by
    have hb : BddBelow (Set.range fun z : D => ‖embed φ a - z.val‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z,rfl⟩
      exact norm_nonneg _
    exact ciInf_le hb (⟨y,hy⟩ : D)
  refine le_antisymm (le_ciInf fun w => ?_) (best _ v hm)
  have hclosed : IsClosed {z : φ.GNS | ‖embed φ a - v‖ ≤ ‖embed φ a - z‖} :=
    isClosed_le continuous_const (by fun_prop)
  refine closure_minimal (s := (rowsC φ X V : Set φ.GNS)) ?_ hclosed w.property
  rintro _ ⟨P,rfl⟩
  apply le_trans _ (symm_distance φ X V htr ha hx hu hv P)
  unfold v
  rw [Submodule.starProjection_minimal]
  have hy : action φ X (symm P) V 0 ∈ rows φ X V := ⟨symm P,symm_real P,rfl⟩
  exact best _ _ ((rows φ X V).le_topologicalClosure hy)

end
end Microstates.ComplexRows
