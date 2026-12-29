import Microstates.CornerFrame

namespace Microstates.CornerClosure
open ProjectionCorner CornerTrace CornerJet CStarAbsorption ThreeSteps MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (s : Support A) (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)

theorem distance (a b : space s) : gap τ a.val b.val =
    scale s τ * gap (state s τ) a b :=
  CornerTrace.norm s τ (a-b)

theorem up (hp : s.p ∈ B) {x : space s} (h : x ∈ close (state s τ) (base s B hp)) :
    x.val ∈ close τ B := by
  intro ε he
  obtain ⟨a,ha,e⟩ := h _ (div_pos he (scale_pos s τ))
  refine ⟨a.val,ha,?_⟩
  rw [distance,mul_comm]
  exact (lt_div_iff₀ (scale_pos s τ)).mp e

theorem restore_zero {x : space s} (h : τ.positiveMap x.val = 0) :
    (state s τ).positiveMap x = 0 := by
  rw [restore s τ x] at h
  exact (mul_eq_zero.mp h).resolve_left (positive s τ).ne'

theorem move (S : Bool → Set (space s)) (T : Bool → Set A)
    (sub : ∀ i x, x ∈ T i → ∃ y ∈ S i, y.val = x)
    (hf : CornerWord.Free (state s τ) S) : CornerWord.Free τ T := by
  intro i x h
  suffices ∃ y : space s, y.val = x ∧ CornerWord.Alternating (state s τ) S i y by
    obtain ⟨y,rfl,hy⟩ := this
    rw [restore s τ y,hf hy,mul_zero]
  induction h with
  | single j x hx z =>
    obtain ⟨y,hy,rfl⟩ := sub j x hx
    exact ⟨y,rfl,.single _ _ hy (restore_zero s τ z)⟩
  | @cons i j w x hx z ne _ ih =>
    obtain ⟨a,ha,rfl⟩ := sub i x hx
    obtain ⟨b,rfl,hb⟩ := ih
    exact ⟨a*b,rfl,.cons a ha (restore_zero s τ z) ne hb⟩

end
end Microstates.CornerClosure
