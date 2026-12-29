import Microstates.GridLaw
import Microstates.BlockFree

namespace Microstates.GridFuture
open CStarAbsorption FreeConjugation SuccessiveLayers TimeRestriction BlockSpan
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A)
    (T : ℕ → ℝ)

def tags (I : Type) : Option Unit → Set (Option (ℕ × I))
  | none => {none}
  | some _ => {p | p ≠ none}

def blocks (i : Option Unit) := blockAlg (GridLaw.raw W S T) (tags I i)

theorem free (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (ht : Monotone T) (hz : 0 ≤ T 0) :
    Free τ.positiveMap.toLinearMap (blocks W S T) := by
  have hraw : Free τ.positiveMap.toLinearMap (GridLaw.raw W S T) := by
    have eq : GridLaw.raw W S T = family (StepRotation.layer W S T (fun _ _ => 1)) := by
      funext p
      rcases p with _|⟨k,i⟩
      · rfl
      ext z
      let D := sides (W (T k)) (fun j => S (T (k+1)) j - S (T k) j)
      change z ∈ D (some i) ↔ z ∈ rotated D (fun _ : I => (1 : unitary A)) (some i)
      rw [mem_rotated]
      simp
    rw [eq]
    exact StepRotation.free τ W S T _ h ht hz (fun n _ => (W (T n)).one_mem)
  apply BlockFree.free τ _ hraw (tags I)
  rintro (_|⟨⟩) (_|⟨⟩) ne <;> simp_all only [ne_eq, not_true_eq_false, tags,
    Set.disjoint_left, Set.mem_singleton_iff, Set.mem_setOf_eq] <;> grind

omit [PartialOrder A] in
theorem inside {i : Option Unit} {p : Option (ℕ × I)} (hp : p ∈ tags I i) :
    GridLaw.raw W S T p ≤ blocks W S T i :=
  fun x hx => StarAlgebra.subset_adjoin ℂ _ (show ∃ j ∈ tags I i, x ∈ GridLaw.raw W S T j
    from ⟨p,hp,hx⟩)

omit [PartialOrder A] in
theorem diff (n : ℕ) (i : I) :
    S (T n) i - S (T 0) i ∈ blocks W S T (some ()) := by
  induction n with
  | zero => rw [sub_self]; exact zero_mem _
  | succ n ih =>
    rw [← sub_add_sub_cancel (S (T (n+1)) i) (S (T n) i) (S (T 0) i)]
    exact add_mem (inside W S T (p := some (n,i)) (by simp [tags])
      (StarAlgebra.subset_adjoin ℂ {S (T (n+1)) i - S (T n) i} (Set.mem_singleton _))) ih

end
end Microstates.GridFuture
