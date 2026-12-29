import Microstates.ComplexRows
import Microstates.RightAction

namespace Microstates.RowOrbit
open scoped ComplexOrder
open ComplexRows TracialAction RightAction PolynomialAction MicrostateProfile
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

theorem reduces (D : Submodule ℂ H) [D.HasOrthogonalProjection] (T : Op)
    (ht : IsSelfAdjoint T) (h : ∀ x ∈ D, T x ∈ D) :
    T * D.starProjection = D.starProjection * T := by
  apply ContinuousLinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (D.starProjection_apply_mem x))
  intro y hy
  change inner ℂ (T x - T (D.starProjection x)) y = 0
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ht.star_eq]
  exact D.starProjection_inner_eq_zero x _ (h y hy)

theorem invariant {ι : Type*} (D : Submodule ℂ H) [D.HasOrthogonalProjection] (T : ι → Op)
    (ht : ∀ i, IsSelfAdjoint (T i)) (h : ∀ i x, x ∈ D → T i x ∈ D)
    (B : Op) (hb : B ∈ Set.centralizer (Set.centralizer (Set.range T))) (x : H) (hx : x ∈ D) :
    B x ∈ D := by
  have hc : D.starProjection ∈ Set.centralizer (Set.range T) := by
    rintro _ ⟨i,rfl⟩
    exact reduces D _ (ht i) (h i)
  have he := DFunLike.congr_fun (hb _ hc) x
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    D.starProjection_eq_self_iff.mpr hx] at he
  exact D.starProjection_eq_self_iff.mp he

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (X : Fin n → A) (V : Fin m → φ.GNS)

theorem monomial (a b : List (Fin n)) (j : Fin m) :
    right φ (word X b) (φ.gnsStarAlgHom (word X a) (V j)) ∈ rowsC φ X V := by
  refine ⟨[⟨0,j,a,b,1⟩], ?_⟩
  simp [action]

include htr in
theorem gen_mem (j : Fin m) : V j ∈ rowsC φ X V := by
  have he : op φ htr 1 = 1 := by
    apply ContinuousLinearMap.ext
    refine RightAction.induction φ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a
      rw [op_embed, mul_one, ContinuousLinearMap.one_apply]
  have h := monomial φ X V [] [] j
  change op φ htr 1 (φ.gnsStarAlgHom 1 (V j)) ∈ _ at h
  rwa [map_one, he, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at h

theorem preserves (T : φ.GNS →L[ℂ] φ.GNS)
    (h : ∀ a b j, T (right φ (word X b) (φ.gnsStarAlgHom (word X a) (V j))) ∈ rowsC φ X V)
    (x : φ.GNS) (hx : x ∈ closedRows φ X V) : T x ∈ closedRows φ X V := by
  have hsub : (rowsC φ X V : Set φ.GNS) ⊆ T ⁻¹' (closedRows φ X V : Set φ.GNS) := by
    rintro _ ⟨P,rfl⟩
    apply (rowsC φ X V).le_topologicalClosure
    change T (action φ X P V 0) ∈ rowsC φ X V
    induction P with
    | nil => simp [action]
    | cons p P ih =>
      rw [action, if_pos (Subsingleton.elim 0 p.i), map_add, map_smul]
      exact add_mem ((rowsC φ X V).smul_mem p.z (h _ _ _)) ih
  exact closure_minimal hsub ((rowsC φ X V).isClosed_topologicalClosure.preimage T.continuous) hx

include htr in
theorem left_mem (i : Fin n) (x : φ.GNS) (hx : x ∈ closedRows φ X V) :
    φ.gnsStarAlgHom (X i) x ∈ closedRows φ X V := by
  refine preserves φ X V _ ?_ x hx
  intro a b j
  have h := monomial φ X V (i :: a) b j
  rw [word_cons, map_mul, ContinuousLinearMap.mul_apply] at h
  change op φ htr _ _ ∈ _ at h
  rw [RightAction.commute] at h
  exact h

theorem right_mem (i : Fin n) (x : φ.GNS) (hx : x ∈ closedRows φ X V) :
    op φ htr (X i) x ∈ closedRows φ X V := by
  refine preserves φ X V _ ?_ x hx
  intro a b j
  have h := monomial φ X V a (b ++ [i]) j
  have ew : word X (b ++ [i]) = word X b * X i := by simp [word]
  rw [ew] at h
  change op φ htr _ _ ∈ _ at h
  rw [op_mul, ContinuousLinearMap.mul_apply] at h
  exact h

abbrev generated {ι : Type*} (T : ι → Op) := Set.centralizer (Set.centralizer (Set.range T))

abbrev bimodule : Submodule ℂ φ.GNS :=
  (Submodule.span ℂ {v | ∃ (j : Fin m) (L R : φ.GNS →L[ℂ] φ.GNS),
    L ∈ generated (fun i => φ.gnsStarAlgHom (X i)) ∧
    R ∈ generated (fun i => op φ htr (X i)) ∧ v = R (L (V j))}).topologicalClosure

theorem left_word (a : List (Fin n)) :
    φ.gnsStarAlgHom (word X a) ∈ generated (fun i => φ.gnsStarAlgHom (X i)) := by
  intro T hT
  induction a with
  | nil => simp
  | cons i a ih =>
    have h := hT _ (Set.mem_range_self i)
    rw [word_cons, map_mul, ← mul_assoc, ← h, mul_assoc, ih, mul_assoc]

theorem right_word (a : List (Fin n)) :
    op φ htr (word X a) ∈ generated (fun i => op φ htr (X i)) := by
  intro T hT
  induction a with
  | nil =>
    have he : op φ htr 1 = 1 := by
      apply ContinuousLinearMap.ext
      refine RightAction.induction φ ?_ ?_
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · intro x
        rw [op_embed, mul_one, ContinuousLinearMap.one_apply]
    rw [word_nil,he,one_mul,mul_one]
  | cons i a ih =>
    have h := hT _ (Set.mem_range_self i)
    rw [word_cons, op_mul, ← mul_assoc, ih, mul_assoc, ← h, mul_assoc]

theorem row_eq (hx : ∀ i, IsSelfAdjoint (X i)) :
    closedRows φ X V = bimodule φ htr X V := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨P,rfl⟩
    change action φ X P V 0 ∈ bimodule φ htr X V
    induction P with
    | nil => exact (bimodule φ htr X V).zero_mem
    | cons p P ih =>
      rw [action, if_pos (Subsingleton.elim 0 p.i)]
      refine add_mem ((bimodule φ htr X V).smul_mem _ ?_) ih
      apply Submodule.le_topologicalClosure
      exact Submodule.subset_span ⟨p.j,_,_,left_word φ X p.a,right_word φ htr X p.b,rfl⟩
  · refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,L,R,hL,hR,rfl⟩
    have hl (i : Fin n) : IsSelfAdjoint (φ.gnsStarAlgHom (X i)) := by
      rw [IsSelfAdjoint, ← map_star, (hx i).star_eq]
    have hr (i : Fin n) : IsSelfAdjoint (op φ htr (X i)) := by
      rw [IsSelfAdjoint, star_op, (hx i).star_eq]
    exact invariant _ _ hr (right_mem φ htr X V) R hR _
      (invariant _ _ hl (left_mem φ htr X V) L hL _
        ((rowsC φ X V).le_topologicalClosure (gen_mem φ htr X V j)))

end
end Microstates.RowOrbit
