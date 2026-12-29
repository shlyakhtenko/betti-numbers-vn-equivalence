import Microstates.JetNormal

namespace Microstates.JetAction
open CutJet JetLinear JetNormal
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
    {R : Bool → A → Cuts A → Prop} {x y : A} {d e : Cuts A}

def Acts (τ : A →ₗ[ℂ] ℂ) (R : Bool → A → Cuts A → Prop) (x : A) (d : Cuts A) : Prop :=
  ∀ ⦃y e⦄, Span τ R y e → Span τ R (x*y) (prod x y d e)

theorem left (h : Closed τ R) {i} (a : R i x d) : Acts τ R x d := by
  have u := h.bi a
  intro y e w
  induction w with
  | unit =>
    have eq : prod x 1 d 0 = d := by funext n b c; simp [prod]
    rw [eq, mul_one]
    exact single h a
  | word w => exact prepend h a w
  | add _ _ ih ig =>
    convert Span.add ih ig using 1
    · exact mul_add _ _ _
    · funext n b c
      simp only [prod, add_mul, u.addR, Pi.add_apply]
      abel
  | scale c _ ih =>
    convert Span.scale c ih using 1
    · exact mul_smul_comm _ _ _
    · funext n b f
      simp [prod, u.scaleR, mul_add]

theorem add (h : Closed τ R) (a : Acts τ R x d) (b : Acts τ R y e) :
    Acts τ R (x+y) (d+e) := by
  intro z f w
  have v := bi h w
  convert Span.add (a w) (b w) using 1
  · exact add_mul _ _ _
  · funext n l r
    simp only [prod, mul_add, v.addL, Pi.add_apply]
    abel

theorem scale (h : Closed τ R) (c : ℂ) (a : Acts τ R x d) :
    Acts τ R (c • x) (c • d) := by
  intro z f w
  have v := bi h w
  convert Span.scale c (a w) using 1
  · exact smul_mul_assoc _ _ _
  · funext n l r
    simp [prod, v.scaleL, mul_add]

theorem reduce (h : Closed τ R) {B : Set A} {s : ℕ → A} {K : Cuts A}
    (hb : ∀ b ∈ B, ∃ i, R i b 0) (hs : ∀ m, ∃ i, R i (s m) (atom K m))
    (j : Jet B s K x d) : Span τ R x d := by
  suffices Acts τ R x d by
    have eq : prod x 1 d 0 = d := by funext n b c; simp [prod]
    simpa only [eq, mul_one] using this .unit
  induction j with
  | base b => exact left h (hb _ b).choose_spec
  | letter m => exact left h (hs m).choose_spec
  | add _ _ ih ig => exact add h ih ig
  | sub _ _ ih ig =>
    simpa only [neg_one_smul, sub_eq_add_neg] using add h ih (scale h (-1) ig)
  | smul c _ ih => exact scale h c ih
  | mul _ _ ih ig =>
    intro z f w
    rw [mul_assoc, JetLinear.assoc]
    exact ih (ig w)

end
end Microstates.JetAction
