import Microstates.CoarseAction

/-! Product-trace dimension of the closed left row span in Proposition 4.1. -/
namespace Microstates.CoarseRank
open CoarseIsometry CoarseAction TracialAction RightAction RowOrbit ComplexRows
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {n m k : ℕ} {X : Fin n → A} {S : Fin m → A}

def orbit (T : Fin k → coarse φ X m) : Set (coarse φ X m) :=
  {v | ∃ (i : Fin k) (a b : List (Fin n)) (L : coarse φ X m →L[ℂ] coarse φ X m),
      acts a b L ∧ L (T i) = v}

abbrev rowSpace (T : Fin k → coarse φ X m) :=
  (Submodule.span ℂ (orbit T)).topologicalClosure

def dimension (T : Fin k → coarse φ X m) :=
  ∑ j : Fin m, ‖Submodule.starProjection (𝕜 := ℂ) (E := ↥(coarse φ X m)) (rowSpace T) (basic φ X (j,[],[]))‖^2

variable (ht : ∀ a b, φ (a*b) = φ (b*a))
  (e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X S)
  (he : ∀ p, (e (basic φ X p) : φ.GNS) = noise φ X S p)
  (T : Fin k → coarse φ X m)

include he ht in
theorem algebraic :
    (Submodule.span ℂ (orbit T)).map (realize e).toLinearMap =
      rowsC φ X (fun i => realize e (T i)) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)) ?_
  · rintro _ ⟨i,a,b,L,hL,rfl⟩
    obtain ⟨U,hU,eq⟩ := implement ht e he a b
    change realize e (L (T i)) ∈ rowsC φ X (fun i => realize e (T i))
    rw [unique hL hU,eq]
    exact monomial φ X (fun i => realize e (T i)) a b i
  · rintro _ ⟨P,rfl⟩
    change action φ X P (fun i => realize e (T i)) 0 ∈ (Submodule.span ℂ (orbit T)).map (realize e).toLinearMap
    induction P with
    | nil => exact zero_mem _
    | cons p P ih =>
      rw [action,if_pos (Subsingleton.elim 0 p.i)]
      refine add_mem (Submodule.smul_mem _ _ ?_) ih
      obtain ⟨U,hU,eq⟩ := implement ht e he p.a p.b
      exact ⟨U (T p.j),Submodule.subset_span ⟨p.j,p.a,p.b,U,hU,rfl⟩,eq _⟩

include he in
theorem transport (hx : ∀ i, IsSelfAdjoint (X i)) :
    (rowSpace T).map (realize e).toLinearMap =
      bimodule φ ht X (fun i => realize e (T i)) := by
  rw [← row_eq φ ht X _ hx,closedRows,← algebraic ht e he T]
  refine le_antisymm (Submodule.topologicalClosure_map (realize e).toContinuousLinearMap _) ?_
  apply Submodule.topologicalClosure_minimal
  · exact Submodule.map_mono (Submodule.le_topologicalClosure _)
  · exact (realize e).isometry.isClosedEmbedding.isClosedMap _
      (Submodule.isClosed_topologicalClosure _)

include he in
theorem value (hx : ∀ i, IsSelfAdjoint (X i)) :
    dimension T = ∑ j : Fin m,
      ‖(bimodule φ ht X (fun i => realize e (T i))).starProjection (embed φ (S j))‖^2 := by
  unfold dimension
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := transport ht e he T hx
  have base : realize e (basic φ X (j,[],[])) = embed φ (S j) := by
    change (e (basic φ X (j,[],[])) : φ.GNS) = _
    rw [he]
    simp [noise]
  haveI : ((rowSpace T).map (realize e).toLinearMap).HasOrthogonalProjection := by
    rw [h]; infer_instance
  have hp := LinearIsometry.map_starProjection (𝕜 := ℂ) (realize e) (rowSpace T) (basic φ X (j,[],[]))
  rw [base] at hp
  have hn := congrArg norm hp
  rw [LinearIsometry.norm_map] at hn
  rw [hn]
  congr 2
  exact congrArg (fun p : φ.GNS →L[ℂ] φ.GNS => p (embed φ (S j)))
    (Submodule.starProjection_inj.mpr h)

end
end Microstates.CoarseRank
