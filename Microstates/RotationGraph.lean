import Microstates.JointRotation

namespace Microstates.RotationGraph
open CStarAbsorption JointRotation
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
    {u : ℝ → I → unitary A} {x y z w : A}
    (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hu : ∀ t ≥ 0, ∀ i, (u t i : A) ∈ W t)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem sub (h : Related τ W S u x y) (k : Related τ W S u z w) :
    Related τ W S u (x-z) (y-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

include hs hu in
theorem distance (h : Related τ W S u x y) (k : Related τ W S u z w) :
    dist (J y) (J w) = dist (J x) (J z) := by
  have d := sub h k
  have e := (d.adj.mul d).trace hs hu
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← RotationCauchy.sq,← RotationCauchy.sq]
  exact congrArg Complex.re e

include hs hu in
theorem equality (h : Related τ W S u x y) (k : Related τ W S u z w) :
    y = w ↔ x = z := by
  have e := distance hs hu h k
  have hinj := traceHilbertInclusion_injective (faithfulTraceOfState τ)
  constructor
  · rintro rfl
    exact hinj (dist_eq_zero.mp (e.symm.trans (dist_self _)))
  rintro rfl
  exact hinj (dist_eq_zero.mp (e.trans (dist_self _)))

include hs hu in
theorem equiv (B C : StarSubalgebra ℂ A)
    (hB : ∀ x : B, ∃ y : C, Related τ W S u x.val y.val)
    (hC : ∀ y : C, ∃ x : B, Related τ W S u x.val y.val) :
    ∃ e : B ≃⋆ₐ[ℂ] C, ∀ x : B, Related τ W S u x.val (e x).val := by
  choose f hf using hB
  choose g hg using hC
  have uniq (x : B) (y : C) (h : Related τ W S u x.val y.val) : f x = y :=
    Subtype.ext ((equality hs hu (hf x) h).mpr rfl)
  let e : B ≃⋆ₐ[ℂ] C := {
    toFun := f
    invFun := g
    left_inv := fun x => Subtype.ext ((equality hs hu (hg (f x)) (hf x)).mp rfl)
    right_inv := fun y => uniq _ _ (hg y)
    map_mul' := fun x y => uniq _ _ ((hf x).mul (hf y))
    map_add' := fun x y => uniq _ _ ((hf x).add (hf y))
    map_star' := fun x => uniq _ _ (hf x).adj
    map_smul' := fun c x => uniq _ _ ((hf x).smul c) }
  exact ⟨e,hf⟩

end
end Microstates.RotationGraph
