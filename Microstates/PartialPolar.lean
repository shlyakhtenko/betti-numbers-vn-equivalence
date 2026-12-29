import Microstates.Polar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Polar decomposition with a kernel

The positive square root and the original map induce identical seminorms on the domain.
Their closed ranges are consequently isometrically isomorphic. Extending this isometry
by zero on the kernel gives the partial isometry needed in Lemma 2.6.
-/

namespace Microstates.PartialPolar

open ContinuousLinearMap

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The positive factor of a rectangular operator. -/
noncomputable def modulus (D : H →L[ℂ] W) : H →L[ℂ] H := CFC.sqrt ((adjoint D).comp D)

theorem ker_modulus (D : H →L[ℂ] W) : (modulus D).ker = D.ker := by
  apply Submodule.ext
  intro x
  change modulus D x = 0 ↔ D x = 0
  rw [← norm_eq_zero, modulus, Polar.norm_sqrt_adjoint_comp, norm_eq_zero]

theorem closure_range_modulus (D : H →L[ℂ] W) :
    (modulus D).range.topologicalClosure = D.kerᗮ := by
  have hs : adjoint (modulus D) = modulus D := by
    rw [← star_eq_adjoint]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have h := (modulus D).orthogonal_ker
  rw [hs, ker_modulus] at h
  exact h.symm

theorem commute_modulus (D : H →L[ℂ] W) {T : H →L[ℂ] H}
    (hT : Commute ((adjoint D).comp D) T) : Commute (modulus D) T := by
  rw [modulus, CFC.sqrt_eq_cfc]
  exact hT.cfc_nnreal _

omit [CompleteSpace H] [CompleteSpace W] in
private theorem dense_restrict (D : H →L[ℂ] W) (K : Submodule ℂ W)
    (h : ∀ x, D x ∈ K) (he : D.range.topologicalClosure = K) :
    DenseRange ⇑(LinearMap.codRestrict K D.toLinearMap h) := by
  intro y
  rw [closure_subtype, ← Set.range_comp]
  change y.val ∈ D.range.topologicalClosure
  rw [he]
  exact y.property

/-- The two support equations identify both the initial and final spaces of U. -/
structure IsPolar (D U : H →L[ℂ] W) : Prop where
  factor : ∀ x, U (modulus D x) = D x
  vanishes : ∀ x, D x = 0 → U x = 0
  initial : (adjoint U).comp U = D.kerᗮ.starProjection
  final : U.comp (adjoint U) = D.range.topologicalClosure.starProjection

/-- Polar decomposition for a bounded operator between arbitrary complex Hilbert spaces. -/
theorem exists_polar (D : H →L[ℂ] W) : ∃ U : H →L[ℂ] W, IsPolar D U := by
  let K := D.kerᗮ
  let L := D.range.topologicalClosure
  have hs (x : H) : modulus D x ∈ K := by
    rw [show K = (modulus D).range.topologicalClosure from (closure_range_modulus D).symm]
    exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hd (x : H) : D x ∈ L := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  let s := LinearMap.codRestrict K (modulus D).toLinearMap hs
  let d := LinearMap.codRestrict L D.toLinearMap hd
  have h₁ : DenseRange s := dense_restrict _ K hs (closure_range_modulus D)
  have h₂ : DenseRange d := dense_restrict _ L hd rfl
  let e := LinearEquiv.refl ℂ H
  have hn (x : H) : ‖d (e x)‖ = ‖s x‖ := (Polar.norm_sqrt_adjoint_comp D x).symm
  let V : K ≃ₗᵢ[ℂ] L := e.extendOfIsometry s d h₁ h₂ hn
  have hv (x : H) : V (s x) = d x := e.extendOfIsometry_eq s d h₁ h₂ hn x
  let U := L.subtypeL.comp ((V : K →L[ℂ] L).comp K.orthogonalProjection)
  have hu : adjoint U = K.subtypeL.comp ((V.symm : L →L[ℂ] K).comp L.orthogonalProjection) := by
    unfold U
    rw [adjoint_comp, adjoint_comp, V.adjoint_eq_symm, Submodule.adjoint_orthogonalProjection,
      Submodule.adjoint_subtypeL, comp_assoc]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro x
    change (V (K.orthogonalProjection (s x).val)).val = D x
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self, hv]
    rfl
  · intro x hx
    change (V (D.kerᗮ.orthogonalProjection x)).val = 0
    rw [Submodule.orthogonalProjection_orthogonal_apply_eq_zero
      (show x ∈ D.ker from hx), map_zero]
    rfl
  · rw [hu]
    apply ContinuousLinearMap.ext
    intro x
    change (V.symm (L.orthogonalProjection (V (K.orthogonalProjection x)).val)).val =
      (K.orthogonalProjection x).val
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self, V.symm_apply_apply]
  · rw [hu]
    apply ContinuousLinearMap.ext
    intro y
    change (V (K.orthogonalProjection (V.symm (L.orthogonalProjection y)).val)).val =
      (L.orthogonalProjection y).val
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self, V.apply_symm_apply]

/-- An intertwining identity for D passes to its partial isometry whenever the
domain operator commutes with the Gram operator. -/
theorem IsPolar.intertwine {D U : H →L[ℂ] W} (hU : IsPolar D U)
    {T : H →L[ℂ] H} {B : W →L[ℂ] W} (hc : Commute ((adjoint D).comp D) T)
    (he : ∀ x, D (T x) = B (D x)) (x : H) : U (T x) = B (U x) := by
  have hclosed : IsClosed {y | U (T y) = B (U y)} :=
    isClosed_eq (U.continuous.comp T.continuous) (B.continuous.comp U.continuous)
  have hsub : Set.range (modulus D) ⊆ {y | U (T y) = B (U y)} := by
    rintro _ ⟨y, rfl⟩
    have hm := DFunLike.congr_fun (commute_modulus D hc).eq y
    rw [mul_apply, mul_apply] at hm
    change U (T (modulus D y)) = B (U (modulus D y))
    rw [← hm, hU.factor, hU.factor, he]
  obtain ⟨y, hy, z, hz, rfl⟩ := D.ker.exists_add_mem_mem_orthogonal x
  rw [← closure_range_modulus D] at hz
  have hz' : U (T z) = B (U z) := closure_minimal hsub hclosed hz
  change D y = 0 at hy
  have hy' : D (T y) = 0 := by rw [he, hy, map_zero]
  rw [map_add, map_add, map_add U, map_add B, hU.vanishes _ hy', hU.vanishes _ hy,
    map_zero, hz']

end Microstates.PartialPolar
