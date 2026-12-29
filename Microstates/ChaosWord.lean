import Microstates.ChaosInterval

/-! Simple Wigner integrals indexed by the position of their latest increment. -/
namespace Microstates.ChaosWord
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosInterval
variable {n m k l : ℕ} {t u : ℝ}

inductive Word (S : ℝ → I → A) : ℝ → ℕ → A → Prop
  | scalar (t : ℝ) : Word S t 0 1
  | node {a b t : ℝ} {n m : ℕ} {x y : A} (i : I)
      (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
      (hx : Word S a n x) (hy : Word S a m y) :
      Word S t (n+1+m) (inc S a b i x y)

theorem later (h : Word S t n x) (htu : t ≤ u) : Word S u n x := by
  cases h with
  | scalar => exact .scalar u
  | node i ha hab hbt hx hy => exact .node i ha hab (hbt.trans htu) hx hy

variable [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)

include hs in
theorem adapted (h : Word S t n x) : x ∈ W t := by
  induction h with
  | scalar => exact one_mem _
  | node i ha hab hbt _ _ hx hy => exact hs.mono hbt (ChaosInterval.mem hs ha hab hx hy)

include ht hs

theorem degree (hx : Word S t n x) (hr : Word S u k r) (hne : n ≠ k) :
    τ (star x * r) = 0 := by
  induction hx generalizing u k r with
  | scalar =>
    cases hr with
    | scalar => exact (hne rfl).elim
    | node i ha hab hbt hx hy =>
      exact center ht hs ha hab (adapted hs hx) (adapted hs hy) (one_mem _)
  | @node a b t n m x y i ha hab hbt hx hy ihx ihy =>
    cases hr with
    | scalar =>
      exact ChaosInterval.swap ht (center ht hs ha hab (adapted hs hx) (adapted hs hy) (one_mem _))
    | @node c d u k l r s j hc hcd hdu hr hs' =>
      refine orthogonal ht hs ha hab hc hcd (adapted hs hx) (adapted hs hy)
        (adapted hs hr) (adapted hs hs') ?_
      by_cases e : n = k
      · exact .inr (ihy hs' (by omega))
      · exact .inl (ihx hr e)

theorem positions (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : Word S a n x) (hy : Word S a m y) (hr : Word S c k r) (hs' : Word S c l s)
    (hne : n ≠ k ∨ m ≠ l) :
    τ (star (inc S a b i x y) * inc S c d j r s) = 0 :=
  orthogonal ht hs ha hab hc hcd (adapted hs hx) (adapted hs hy)
    (adapted hs hr) (adapted hs hs') (hne.imp (degree ht hs hx hr) (degree ht hs hy hs'))

def layer (S : ℝ → I → A) (t : ℝ) (n : ℕ) :=
  Submodule.span ℂ {x | Word S t n x}

theorem layers (hx : x ∈ layer S t n) (hr : r ∈ layer S u k) (hne : n ≠ k) :
    τ (star x * r) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hr using Submodule.span_induction with
    | mem r hr => exact degree ht hs hx hr hne
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [mul_add, h1, h2]
    | smul _ _ _ h => simp [h]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [add_mul, h1, h2]
  | smul _ _ _ h => simp [h]

end
end Microstates.ChaosWord
