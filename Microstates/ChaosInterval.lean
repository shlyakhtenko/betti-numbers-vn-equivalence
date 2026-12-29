import Microstates.StepIsometry

/-! Orthogonality of two latest-time increments on arbitrary intervals. -/
namespace Microstates.ChaosInterval
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

def inc (S : ℝ → I → A) (a b : ℝ) (i : I) (x y : A) :=
  x * (S b i - S a i) * y

theorem cut (S : ℝ → I → A) (a b c : ℝ) (i : I) (x y : A) :
    inc S a c i x y = inc S a b i x y + inc S b c i x y := by
  unfold inc
  rw [← add_mul, ← mul_add, sub_add_sub_cancel' ]

theorem swap (ht : FaithfulTrace τ) {u v : A} (h : τ (star u * v) = 0) :
    τ (star v * u) = 0 := by
  simpa only [star_mul, star_star, h, star_zero] using ht.star_eq (star u * v)

variable [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)

include hs in
theorem mem (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ∈ W a) (hy : y ∈ W a) :
    inc S a b i x y ∈ W b :=
  mul_mem (mul_mem (hs.mono hab hx)
    (sub_mem (hs.adapted b (ha.trans hab) i) (hs.mono hab (hs.adapted a ha i)))) (hs.mono hab hy)

include ht hs

theorem center (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ∈ W a) (hy : y ∈ W a)
    {u : A} (hu : u ∈ W a) : τ (star u * inc S a b i x y) = 0 := by
  rw [inc, ← mul_assoc, ← mul_assoc, ht.trace _ y, ← mul_assoc]
  exact hs.centered i a b ha hab _ (mul_mem hy (mul_mem (star_mem hu) hx))

theorem sameEnd (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (hx : x ∈ W a) (hy : y ∈ W a) (hr : r ∈ W c) (hs' : s ∈ W c)
    (h : τ (star x * r) = 0 ∨ τ (star y * s) = 0) :
    τ (star (inc S a b i x y) * inc S c b j r s) = 0 := by
  have hc := ha.trans hac
  rw [cut S a c b i, star_add, add_mul, map_add,
    center ht hs hc hcb hr hs' (mem hs ha hac hx hy), zero_add]
  have he := piece_covariance ht hs hc hcb i j 1 1
    (hs.mono hac hx) (hs.mono hac hy) hr hs'
  rcases h with h|h <;> simpa [piece, inc, pairing, h] using he

theorem ordered (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (hbd : b ≤ d)
    (hx : x ∈ W a) (hy : y ∈ W a) (hr : r ∈ W c) (hs' : s ∈ W c)
    (h : τ (star x * r) = 0 ∨ τ (star y * s) = 0) :
    τ (star (inc S a b i x y) * inc S c d j r s) = 0 := by
  rcases le_total b c with hbc|hcb
  · exact center ht hs hc hcd hr hs' (hs.mono hbc (mem hs ha hab hx hy))
  rw [cut S c b d j, mul_add, map_add, center ht hs (ha.trans hab) hbd
    (hs.mono hcb hr) (hs.mono hcb hs') (mem hs ha hab hx hy), add_zero]
  rcases le_total a c with hac|hca
  · exact sameEnd ht hs ha hac hcb hx hy hr hs' h
  exact swap ht (sameEnd ht hs hc hca hab hr hs' hx hy (h.imp (swap ht) (swap ht)))

theorem orthogonal (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : x ∈ W a) (hy : y ∈ W a) (hr : r ∈ W c) (hs' : s ∈ W c)
    (h : τ (star x * r) = 0 ∨ τ (star y * s) = 0) :
    τ (star (inc S a b i x y) * inc S c d j r s) = 0 := by
  rcases le_total b d with hbd|hdb
  · exact ordered ht hs ha hab hc hcd hbd hx hy hr hs' h
  exact swap ht (ordered ht hs hc hcd ha hab hdb hr hs' hx hy (h.imp (swap ht) (swap ht)))

end
end Microstates.ChaosInterval
