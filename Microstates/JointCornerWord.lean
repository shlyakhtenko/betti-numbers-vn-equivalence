import Microstates.CornerWord

/-! Group reduced words into maximal strings avoiding a distinguished index.
Freeness of the smaller family centers each such string. -/
namespace Microstates.JointCornerWord
open CStarAbsorption CornerWord
open scoped ComplexOrder
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (S : I → Set A) (s : Set I)
local notation "t" => τ.positiveMap

inductive Word : I → A → Prop
  | single {i x} (hi : i ∈ s) (hx : x ∈ S i) (hz : t x = 0) : Word i x
  | cons {i j x y} (hi : i ∈ s) (hx : x ∈ S i) (hz : t x = 0)
      (ne : i ≠ j) (tail : Word j y) : Word i (x*y)

def Joint : Prop := ∀ ⦃i x⦄, Word τ S s i x → t x = 0

variable (k : I) (T : Bool → Set A)

inductive Split : I → A → Prop
  | hit {x} (h : Alternating τ T true x) : Split k x
  | plain {i x} (h : Word τ S s i x) : Split i x
  | prefixWord {i x y} (h : Word τ S s i x) (a : Alternating τ T true y) : Split i (x*y)

variable {τ S s k T} {i j : I} {x y : A}

theorem first (h : Word τ S s i x) : i ∈ s := by
  cases h with
  | single hi => exact hi
  | cons hi => exact hi

theorem block (h : Word τ S s i x) (hs : ∀ j ∈ s, S j ⊆ T false)
    (hm : ∀ a b, a ∈ T false → b ∈ T false → a*b ∈ T false) : x ∈ T false := by
  induction h with
  | single hi hx _ => exact hs _ hi hx
  | cons hi hx _ _ _ ih => exact hm _ _ (hs _ hi hx) ih

theorem prepend (hi : i ∈ s) (hx : x ∈ S i) (hz : t x = 0) (ne : i ≠ j)
    (h : Split τ S s k T j y) : Split τ S s k T i (x*y) := by
  cases h with
  | hit a => exact .prefixWord (.single hi hx hz) a
  | plain g => exact .plain (.cons hi hx hz ne g)
  | prefixWord g a => rw [← mul_assoc]; exact .prefixWord (.cons hi hx hz ne g) a

theorem avoid (hj : i ≠ k) (h : Split τ S s k T i x) (hf : Joint τ S s)
    (hs : ∀ j ∈ s, S j ⊆ T false)
    (hm : ∀ a b, a ∈ T false → b ∈ T false → a*b ∈ T false) :
    Alternating τ T false x := by
  cases h with
  | hit _ => exact (hj rfl).elim
  | plain g => exact .single false _ (block g hs hm) (hf g)
  | prefixWord g a => exact .cons _ (block g hs hm) (hf g) (by decide) a

theorem insertFree (hf : Joint τ S s) (ht : Free τ T) (hk : S k ⊆ T true)
    (hs : ∀ j ∈ s, S j ⊆ T false)
    (hm : ∀ a b, a ∈ T false → b ∈ T false → a*b ∈ T false) :
    Joint τ S (insert k s) := by
  intro i x h
  have g : Split τ S s k T i x := by
    induction h with
    | single hi hx hz =>
      rcases hi with rfl | hi
      · exact .hit (.single true _ (hk hx) hz)
      · exact .plain (.single hi hx hz)
    | cons hi hx hz ne _ ih =>
      rcases hi with rfl | hi
      · exact .hit (.cons _ (hk hx) hz (by decide) (avoid ne.symm ih hf hs hm))
      · exact prepend hi hx hz ne ih
  cases g with
  | hit a => exact ht a
  | plain w => exact hf w
  | prefixWord w a => exact ht (.cons (i := false) _ (block w hs hm) (hf w) (by decide) a)

end Microstates.JointCornerWord
