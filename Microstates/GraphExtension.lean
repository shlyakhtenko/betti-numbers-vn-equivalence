import Microstates.MaxGraph

/-! Extend a graph by continuity on its initial space and by zero on the complement. -/
namespace Microstates.GraphExtension
open ContinuousLinearMap MaxGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H
local notation "Graph" => Submodule ℂ (H × H)

noncomputable def first (M : Graph) := (LinearMap.fst ℂ H H).comp M.subtype
noncomputable def second (M : Graph) := (LinearMap.snd ℂ H H).comp M.subtype

theorem dense (M : Graph) (f : M →ₗ[ℂ] H) (h : ∀ x, f x ∈ (LinearMap.range f).topologicalClosure) :
    DenseRange ⇑(LinearMap.codRestrict (LinearMap.range f).topologicalClosure f h) := by
  intro y
  rw [closure_subtype, ← Set.range_comp]
  exact y.property

variable [CompleteSpace H]

structure Extends (M : Graph) (U : Op) : Prop where
  forward : ∀ z ∈ M, U z.1 = z.2
  backward : ∀ z ∈ M, adjoint U z.2 = z.1
  initial : (adjoint U).comp U = (LinearMap.range (first M)).topologicalClosure.starProjection

theorem extend {R : Op → Op → Prop} {M : Graph} (hm : Good R M) :
    ∃ U : Op, Extends M U := by
  let K := (LinearMap.range (first M)).topologicalClosure
  let L := (LinearMap.range (second M)).topologicalClosure
  have hs (x : M) : first M x ∈ K := Submodule.le_topologicalClosure _ ⟨x,rfl⟩
  have hd (x : M) : second M x ∈ L := Submodule.le_topologicalClosure _ ⟨x,rfl⟩
  let s := LinearMap.codRestrict K (first M) hs
  let d := LinearMap.codRestrict L (second M) hd
  let e := LinearEquiv.refl ℂ M
  have hn (x : M) : ‖d (e x)‖ = ‖s x‖ := (hm x.val x.property).1.symm
  let V : K ≃ₗᵢ[ℂ] L := e.extendOfIsometry s d (dense M _ hs) (dense M _ hd) hn
  have hv (x : M) : V (s x) = d x :=
    e.extendOfIsometry_eq s d (dense M _ hs) (dense M _ hd) hn x
  let U := L.subtypeL.comp ((V : K →L[ℂ] L).comp K.orthogonalProjection)
  have hu : adjoint U = K.subtypeL.comp ((V.symm : L →L[ℂ] K).comp L.orthogonalProjection) := by
    unfold U
    rw [adjoint_comp, adjoint_comp, V.adjoint_eq_symm, Submodule.adjoint_orthogonalProjection,
      Submodule.adjoint_subtypeL, comp_assoc]
  refine ⟨U, ?_, ?_, ?_⟩
  · intro z hz
    let x : M := ⟨z,hz⟩
    change (V (K.orthogonalProjection (s x).val)).val = (d x).val
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self,hv]
  · intro z hz
    let x : M := ⟨z,hz⟩
    rw [hu]
    change (V.symm (L.orthogonalProjection (d x).val)).val = (s x).val
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self,← hv,V.symm_apply_apply]
  · rw [hu]
    apply ContinuousLinearMap.ext
    intro x
    change (V.symm (L.orthogonalProjection (V (K.orthogonalProjection x)).val)).val =
      (K.orthogonalProjection x).val
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self,V.symm_apply_apply]

variable {M : Submodule ℂ (H × H)} {U : H →L[ℂ] H}

theorem Extends.zero (h : Extends M U) (x : H)
    (hx : x ∈ (LinearMap.range (first M)).topologicalClosureᗮ) : U x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← adjoint_inner_left,← comp_apply,h.initial,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hx,inner_zero_left]

theorem Extends.partial (h : Extends M U) : U * star U * U = U := by
  rw [mul_assoc,star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  change U (((adjoint U).comp U) x) = U x
  rw [h.initial]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact h.zero _ (Submodule.sub_starProjection_mem_orthogonal _)

theorem Extends.intertwine (h : Extends M U) {R : Op → Op → Prop} (hm : Good R M)
    {A B : Op} (hab : R A B) (hab' : R (adjoint A) (adjoint B)) : U*A = B*U := by
  let K := (LinearMap.range (first M)).topologicalClosure
  have he (x : H) (hx : x ∈ K) : U (A x) = B (U x) := by
    refine closure_minimal ?_ (isClosed_eq (U.continuous.comp A.continuous)
      (B.continuous.comp U.continuous)) hx
    rintro _ ⟨z,rfl⟩
    change U (A z.val.1) = B (U z.val.1)
    rw [h.forward z.val z.property]
    exact h.forward _ ((hm _ z.property).2 _ _ hab)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,hy,z,hz,rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have ha : A z ∈ Kᗮ := by
    unfold K
    rw [Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    rintro _ ⟨w,rfl⟩
    rw [← adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal
      (show adjoint A (first M w) ∈ K from Submodule.le_topologicalClosure _
        ⟨⟨_,(hm _ w.property).2 _ _ hab'⟩,rfl⟩) hz
  simp only [mul_apply,map_add,he y hy,h.zero z hz,h.zero _ ha,map_zero]

theorem maximal (R : Op → Op → Prop) (hs : ∀ A B, R A B → R (star A) (star B)) :
    ∃ V : Op, V * star V * V = V ∧ (∀ A B, R A B → V*A = B*V) ∧
      ∀ D : Op, (∀ A B, R A B → D*A = B*D) → D*star V = 0 → star D*V = 0 → D = 0 := by
  obtain ⟨N,hn⟩ := exists_maximal R
  obtain ⟨V,hv⟩ := extend hn.1
  refine ⟨V,hv.partial,fun A B h => hv.intertwine hn.1 h (hs A B h),?_⟩
  intro D hd hl hr
  apply exhausted hn D
  · intro A B h
    have e := congrArg star (hd _ _ (hs A B h))
    simp only [star_mul,star_star] at e
    change star D * D * A = A * (star D * D)
    rw [mul_assoc,hd A B h,← mul_assoc,← e,mul_assoc]
  · exact fun A B h x => DFunLike.congr_fun (hd A B h) x
  intro z hz
  constructor
  · rw [← hv.backward z hz]
    exact DFunLike.congr_fun hl z.2
  · rw [← hv.forward z hz]
    exact DFunLike.congr_fun hr z.1

end Microstates.GraphExtension
