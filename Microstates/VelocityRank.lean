import Microstates.VelocityPair

/-! The rank and first-chaos hypotheses used in the packing argument for Theorem C. -/
namespace Microstates.VelocityRank
open TracialAction RightAction RowOrbit DiagonalNoise Complementation MatrixTrace VelocityPair
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m : ℕ} (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))
  (u : G →* A) (S : Fin m → A)
  (L : PiLp 2 (fun _ : Fin m => GroupHilbert G) →ₗᵢ[ℂ] φ.GNS)
  (hL : ∀ i, L (basic i) = orbit φ u S i)
  (X : Fin (m+m) → A) (hx : ∀ i, IsSelfAdjoint (X i))
  (gen : ∀ g, u g ∈ Algebra.adjoin ℂ (Set.range X))

local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

include hL hx gen in
theorem noise (x : W) : L x ∈ bimodule φ ht X (fun i => embed φ (S i)) := by
  let B := bimodule φ ht X (fun i => embed φ (S i))
  have sub : GramEquivalence.closedSpan basic ≤ B.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
    rintro _ ⟨⟨i,g⟩,rfl⟩
    change L (basic (i,g)) ∈ B
    rw [hL]
    have h := VelocityModule.generator φ ht X (fun j => embed φ (S j)) hx i
    have a := (VelocityModule.stable φ ht X _ hx (gen g⁻¹) _ h).1
    have b := (VelocityModule.stable φ ht X _ hx (gen g) _ a).2
    rw [left, op_embed] at b
    exact b
  rw [DiagonalNoise.full] at sub
  exact sub (show x ∈ (⊤ : Submodule ℂ W) from trivial)

include hL hx gen in
theorem comparison (s : Fin m → G) (M : W →L[ℂ] W) (hm : InAlgebra M) (ha : 0 ≤ M) :
    let D := fun i => L (M (basic (i,1)))
    let V := velocity φ ht u s D
    (∀ i, V i ∈ bimodule φ ht X (fun j => embed φ (S j))) ∧
    Rank.rank M ≤ ∑ i, ‖(bimodule φ ht X V).starProjection (embed φ (S i))‖^2 := by
  intro D V
  refine ⟨forward φ ht u s D X hx gen _ (fun i => noise φ ht u S L hL X hx gen _) ,
    DiagonalOrbit.lower φ ht u S L hL M hm ha _ (contains φ ht u s D X hx gen) ?_⟩
  intro g x h
  exact (VelocityModule.stable φ ht X V hx (gen g) _
    (VelocityModule.stable φ ht X V hx (gen g⁻¹) _ h).1).2

end
end Microstates.VelocityRank
