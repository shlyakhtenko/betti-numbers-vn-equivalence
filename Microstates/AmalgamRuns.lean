import Microstates.JointCornerWord

namespace Microstates.AmalgamRuns
open CStarAbsorption CornerWord JointCornerWord
open scoped ComplexOrder
variable {A : Type} [CStarAlgebra A] [PartialOrder A]

structure Data where
  base : StarSubalgebra ℂ A
  factor : Bool → StarSubalgebra ℂ A
  letters : Bool → Set A
  old : ∀ i, base ≤ factor i
  fresh : ∀ i, letters i ⊆ factor i

variable (τ : FaithfulTracialState A) (D : Data (A := A))
local notation "t" => τ.positiveMap

def row (i : Bool) : Bool → Set A
  | false => D.base
  | true => D.letters i

def family : Option Bool → Set A
  | none => D.base
  | some i => D.letters i

def kernel (i : Bool) : Set A :=
  {x | x ∈ D.factor i ∧ ∀ b ∈ D.base, t (b*x) = 0}

variable (hf : ∀ i, Free τ (row D i))

include hf in
theorem centered {i x} (hx : Alternating τ (row D i) true x) :
    x ∈ kernel τ D i := by
  constructor
  · have sub (b : Bool) : row D i b ⊆ D.factor i := by
      cases b
      · exact D.old i
      · exact D.fresh i
    suffices ∀ j a, Alternating τ (row D i) j a → a ∈ D.factor i from this _ _ hx
    intro j a h
    induction h with
    | single k y hy _ => exact sub k hy
    | cons y hy _ _ _ ih => exact (D.factor i).mul_mem (sub _ hy) ih
  intro b hb
  let c := b - t b • (1 : A)
  have hc : c ∈ D.base := D.base.sub_mem hb (D.base.smul_mem D.base.one_mem _)
  have hz : t c = 0 := by simp [c,map_sub,map_smul,τ.normalized]
  have he := hf i (Alternating.cons (i := false) c hc hz (by decide) hx)
  rw [show c = b - t b • (1 : A) from rfl,sub_mul,smul_mul_assoc,one_mul,map_sub,
    map_smul,hf i hx,smul_zero,sub_zero] at he
  exact he

theorem absorb {i x b} (hb : b ∈ D.base) (hx : x ∈ kernel τ D i) :
    b*x ∈ kernel τ D i := by
  refine ⟨(D.factor i).mul_mem (D.old i hb) hx.1,?_⟩
  intro a ha
  rw [← mul_assoc]
  exact hx.2 _ (D.base.mul_mem ha hb)

def tail (i : Bool) (z : A) : Prop :=
  z = 1 ∨ ∃ j, i ≠ j ∧ Alternating τ (kernel τ D) j z

theorem finish {i x z} (h : x ∈ kernel τ D i) (hz : tail τ D i z) :
    Alternating τ (kernel τ D) i (x*z) := by
  have hx := h.2 1 D.base.one_mem
  rw [one_mul] at hx
  rcases hz with rfl | ⟨j,ne,hj⟩
  · rw [mul_one]; exact .single i x h hx
  · exact .cons x h hx ne hj

inductive Runs : Option Bool → A → Prop
  | base {b} (hb : b ∈ D.base) (hz : t b = 0) : Runs none b
  | front {i x z} (hx : Alternating τ (row D i) true x) (hz : tail τ D i z) :
      Runs (some i) (x*z)
  | before {i x z b} (hb : b ∈ D.base) (h0 : t b = 0)
      (hx : Alternating τ (row D i) true x) (hz : tail τ D i z) : Runs none (b*(x*z))


include hf in
theorem collect {j w} (h : Word τ (family D) Set.univ j w) : Runs τ D j w := by
  induction h with
  | @single i x _ hx h0 =>
    cases i with
    | none => exact .base hx h0
    | some i =>
      rw [← mul_one x]
      exact .front (.single true x hx h0) (.inl rfl)
  | @cons i j a w _ ha h0 ne _ ih =>
    cases ih with
    | @base b hb h1 =>
      cases i with
      | none => exact (ne rfl).elim
      | some i =>
        rw [← mul_one (a*w)]
        exact .front (.cons a ha h0 (by decide : true ≠ false) (.single false w hb h1)) (.inl rfl)
    | @front k x z hx hz =>
      cases i with
      | none => exact .before ha h0 hx hz
      | some i =>
        exact .front (.single true a ha h0)
          (.inr ⟨k,fun e => ne (congrArg some e),finish τ D (centered τ D hf hx) hz⟩)
    | @before k x z b hb h1 hx hz =>
      cases i with
      | none => exact (ne rfl).elim
      | some i =>
        by_cases hi : i = k
        · subst i
          rw [← mul_assoc b,← mul_assoc a]
          exact .front (.cons a ha h0 (by decide : true ≠ false)
            (.cons b hb h1 (by decide) hx)) hz
        · rw [← mul_assoc b]
          exact .front (.single true a ha h0)
            (.inr ⟨k,hi,finish τ D (absorb τ D hb (centered τ D hf hx)) hz⟩)

include hf in
theorem joint (hm : Free τ (kernel τ D)) : Joint τ (family D) Set.univ := by
  intro i w h
  cases collect τ D hf h with
  | base _ hz => exact hz
  | front hx hz => exact hm (finish τ D (centered τ D hf hx) hz)
  | before hb _ hx hz =>
    rw [← mul_assoc]
    exact hm (finish τ D (absorb τ D hb (centered τ D hf hx)) hz)

end Microstates.AmalgamRuns
