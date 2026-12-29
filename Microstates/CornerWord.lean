import Microstates.CenteredProduct
import Microstates.CharacterBlocks

/-! Within a character row, scalar centering implies centering over the base. -/
namespace Microstates.CornerWord
open CStarAbsorption CharacterBlocks Multiplicative
open scoped ComplexOrder
variable {A D G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [AddCommGroup D] [Fintype D] [Group G]
    (τ : FaithfulTracialState A) (S : Bool → Set A)
local notation "t" => τ.positiveMap

inductive Alternating : Bool → A → Prop
  | single (i x) (hx : x ∈ S i) (hz : t x = 0) : Alternating i x
  | cons {i k w} (x) (hx : x ∈ S i) (hz : t x = 0) (hne : i ≠ k)
      (tail : Alternating k w) : Alternating i (x*w)

def Free : Prop := ∀ ⦃i w⦄, Alternating τ S i w → t w = 0

variable (u : Multiplicative D →* unitary A)

omit [StarOrderedRing A] in
theorem centered {x : A} {χ : AddChar D ℂ} (hx : block u χ * x = x)
    (hz : t x = 0) (d : D) : t ((u (ofAdd d)).val * x) = 0 := by
  calc
    _ = t ((u (ofAdd d)).val * (block u χ * x)) := by rw [hx]
    _ = 0 := by rw [← mul_assoc,eigen,smul_mul_assoc,hx,map_smul,hz,smul_zero]

omit [StarOrderedRing A] in
theorem compress {B : Type} [Group B] {F : Bool → Type} [∀ i, Group (F i)]
    (f : ∀ i, B →* F i) (j : ∀ i, F i →* G) (v : G →* unitary A)
    (h : ∀ i b, ∃ d : D, v (j i (f i b)) = u (ofAdd d))
    (hm : ∀ i w, CenteredProduct.Word τ f j v S i w → t w = 0)
    (T : Bool → Set A) (hs : ∀ i, T i ⊆ S i)
    (hr : ∀ i x, x ∈ T i → ∃ χ, block u χ * x = x) : Free τ T := by
  have step (i : Bool) (x : A) (hx : x ∈ T i) (hz : t x = 0) (b : B) :
      t ((v (j i (f i b))).val * x) = 0 := by
    obtain ⟨d,hd⟩ := h i b
    obtain ⟨χ,hχ⟩ := hr i x hx
    rw [hd]
    exact centered τ u hχ hz d
  intro i w hw
  apply hm i w
  induction hw with
  | single i x hx hz => exact .single i x (hs i hx) (step i x hx hz)
  | @cons i k w x hx hz ne _ ih => exact .cons x (hs i hx) (step i x hx hz) ne ih

end Microstates.CornerWord
