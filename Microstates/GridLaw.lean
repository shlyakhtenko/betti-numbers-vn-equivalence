import Microstates.RotationBound

namespace Microstates.GridLaw
open CStarAbsorption FreeConjugation TimeRestriction SuccessiveLayers
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A)
    (T : ℕ → ℝ) (u : ℕ → I → unitary A)

def raw := family (fun k => sides (W (T k)) (fun i => S (T (k+1)) i - S (T k) i))

abbrev pair := Paired (raw W S T) (fun p => u p.1 p.2)

omit [PartialOrder A] in
theorem step (i : I) (n : ℕ) :
    pair W S T u (S (T n) i - S (T 0) i) (RotationBound.step S T u i n) := by
  unfold RotationBound.step pair
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,sub_self]
    exact Paired.letter (i := none) (zero_mem _)
  | succ n ih =>
    rw [Finset.sum_range_succ,← sub_add_sub_cancel (S (T (n+1)) i) (S (T n) i) (S (T 0) i),add_comm]
    exact ih.add (Paired.letter (i := some (n,i))
      (StarAlgebra.subset_adjoin ℂ {S (T (n+1)) i - S (T n) i} (Set.mem_singleton _)))

omit [PartialOrder A] in
theorem family_eq :
    rotated (raw W S T) (fun p => u p.1 p.2) = family (StepRotation.layer W S T u) := by
  funext p
  rcases p with _|⟨k,i⟩ <;> rfl

theorem trace (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (ht : Monotone T) (hz : 0 ≤ T 0) (hu : ∀ k i, (u k i : A) ∈ W (T k))
    {x y : A} (e : pair W S T u x y) : τ.positiveMap y = τ.positiveMap x := by
  have hraw : Free τ.positiveMap.toLinearMap (raw W S T) := by
    have eq : raw W S T = family (StepRotation.layer W S T (fun _ _ => 1)) := by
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
  apply Paired.trace_eq (τ := τ.positiveMap.toLinearMap) τ.normalized τ.tracial hraw _ e
  rw [family_eq]
  exact StepRotation.free τ W S T u h ht hz hu

end
end Microstates.GridLaw
