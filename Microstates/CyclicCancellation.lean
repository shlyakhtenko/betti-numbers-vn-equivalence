import Microstates.CocycleDerivative
import Microstates.FreeConjugation

/-! Trace cancellation after differentiating one group letter in a cyclic word. -/
namespace Microstates.CyclicCancellation
open FreeConjugation CocycleDerivative Complementation RealCocycle
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (τ : A →ₗ[ℂ] ℂ) (B : Option Unit → StarSubalgebra ℂ A)
local notation "b" => some ()

def Middle (y : A) : Prop := Reduced τ B b y ∧
  ∀ z, Reduced τ B none z → ∃ a w, a ∈ B b ∧ τ a = 0 ∧ Reduced τ B none w ∧ y*z = a*w

variable {τ B}

theorem single {x : A} (hx : x ∈ B b) (tx : τ x = 0) : Middle τ B x :=
  ⟨.single hx tx,fun z hz => ⟨x,z,hx,tx,hz,rfl⟩⟩

theorem extend {x a y : A} (hx : x ∈ B b) (tx : τ x = 0)
    (ha : a ∈ B none) (ta : τ a = 0) (hy : Middle τ B y) :
    Middle τ B (x * (a*y)) := by
  refine ⟨.cons hx tx (by decide) (.cons ha ta (by decide) hy.1),?_⟩
  intro z hz
  rw [mul_assoc,mul_assoc]
  obtain ⟨l,w,hl,tl,hw,e⟩ := hy.2 _ hz
  rw [e]
  exact ⟨x,_,hx,tx,.cons ha ta (by decide) (.cons hl tl (by decide) hw),rfl⟩

theorem first (hf : Free τ B) (ht : τ 1 = 1) {x z : A} (hx : x ∈ B b) (hz : Reduced τ B none z) :
    τ (x*z) = 0 := by
  have hm : x - τ x • (1 : A) ∈ B b := sub_mem hx ((B b).smul_mem (B b).one_mem _)
  have h := hf (Reduced.cons hm (by simp [ht]) (by decide) hz)
  simpa [sub_mul,smul_mul_assoc,hf hz] using h

variable (hf : Free τ B) (ht : τ 1 = 1) (tr : ∀ a d, τ (a*d) = τ (d*a))
    (u : G →* A) (hm : ∀ g, u g ∈ B none) (hu : ∀ g, g ≠ 1 → τ (u g) = 0)
    {s : A} (hs : s ∈ B b) (ts : τ s = 0)
include hf ht tr hm hu hs ts

theorem term {g : G} (hg : g ≠ 1) (k : G) {y : A} (hy : Middle τ B y) :
    τ (u k * s * u k⁻¹ * u g * y) = 0 := by
  simp only [mul_assoc]
  rw [tr]; simp only [mul_assoc]; rw [← mul_assoc (u k⁻¹),← map_mul]
  by_cases hk : k = 1
  · subst k
    simp only [map_one,mul_one,inv_one,one_mul]
    exact hf (Reduced.cons hs ts (by decide) (.cons (hm g) (hu g hg) (by decide) hy.1))
  obtain ⟨a,w,ha,ta,hw,eq⟩ := hy.2 (u k) (.single (hm k) (hu k hk))
  rw [eq]
  by_cases he : k⁻¹ * g = 1
  · rw [he,map_one,one_mul,← mul_assoc]
    exact first hf ht (mul_mem hs ha) hw
  exact hf (Reduced.cons hs ts (by decide)
    (.cons (hm _) (hu _ he) (by decide) (.cons ha ta (by decide) hw)))

theorem cancel {c : G → GroupHilbert G} (hc : ∀ g, finite (c g))
    {g : G} (hg : g ≠ 1) {y : A} (hy : Middle τ B y) :
    τ (D u s c g * y) = 0 := by
  rw [D,expansion u s (hc g),Finset.sum_mul,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [smul_mul_assoc,smul_mul_assoc,map_smul,term hf ht tr u hm hu hs ts hg k hy,smul_zero]

end
end Microstates.CyclicCancellation
