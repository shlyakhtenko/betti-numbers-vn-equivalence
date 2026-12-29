import Microstates.PastLaw
import Microstates.TailGrid

namespace Microstates.FreshRotation
open CStarAbsorption TraceSequence FreeConjugation TailGrid CommonRefinement
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {W : ℝ → StarSubalgebra ℂ A} {S R : ℝ → I → A}
    {u : ℝ → I → unitary A} {s t : ℝ}

theorem free (hs : 0 ≤ s) (ht : s < t) (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hu : ∀ r ≥ 0, ∀ i, (u r i : A) ∈ W r)
    (hf : Free τ.positiveMap.toLinearMap (TimeRestriction.sides (W s) (fun i => S t i - S s i)))
    (hc : ∀ r ≥ 0, ∀ (g : ℕ → Grid) (b : ℕ → ℕ), Contains g r →
      (∀ n, (g n).time (b n) = r) → ∀ i,
      Converges τ (fun n => RotationBound.step S (g n).time (u ∘ (g n).time) i (b n)) (R r i)) :
    Free τ.positiveMap.toLinearMap (TimeRestriction.sides (W s) (fun i => R t i - R s i)) := by
  obtain ⟨g,gs,gt⟩ := joint hs ht
  obtain ⟨a,ha⟩ := TailGrid.index hs gs
  obtain ⟨b,hb⟩ := TailGrid.index (hs.trans ht.le) gt
  have hab (n : ℕ) : a n ≤ b n := (g n).strictTime.le_iff_le.mp
    ((ha n).le.trans (ht.le.trans (hb n).ge))
  let T (n : ℕ) := tail (g n) (a n)
  have hz (n : ℕ) : T n 0 = s := ha n
  let D := fun n => GridLaw.raw W S (T n)
  let v := fun n (p : ℕ × I) => u (T n p.1) p.2
  refine PastLaw.free (D := D) (u := v) ?_ ?_ ?_ hf
  · intro n x y h
    have h0 := hs.trans (hz n).ge
    have hm : Monotone (T n) := TailGrid.mono _ _
    exact GridLaw.trace τ W S (T n) (u ∘ T n) law hm h0
      (fun k => hu _ (h0.trans (hm (Nat.zero_le k)))) h
  · intro n
    change W s ≤ W (T n 0)
    rw [hz]
  intro i
  have p := hc t (hs.trans ht.le) g b gt hb i
  have q := hc s hs g a gs ha i
  have d := p.add (q.smul (-1))
  simp only [neg_one_smul,← sub_eq_add_neg] at d
  refine ⟨_,d,fun n => ?_⟩
  have e := TailGrid.diff W S u (g n) (hab n) i
  rw [ha,hb] at e
  exact e

end
end Microstates.FreshRotation
