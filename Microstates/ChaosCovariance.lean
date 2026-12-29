import Microstates.ChaosTruncate

namespace Microstates.ChaosCovariance
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosInterval
variable [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)
include ht hs

theorem same (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (i j : I) :
    ∃ z : ℂ, ∀ x ∈ W a, ∀ y ∈ W a, ∀ r ∈ W c, ∀ s ∈ W c,
      τ (star (inc S a b i x y) * inc S c b j r s) = z * pairing τ x y r s := by
  refine ⟨if i = j then ((b-c : ℝ) : ℂ) else 0, ?_⟩
  intro x hx y hy r hr s hs'
  have hc := ha.trans hac
  rw [cut S a c b i, star_add, add_mul, map_add,
    center ht hs hc hcb hr hs' (ChaosInterval.mem hs ha hac hx hy), zero_add]
  have he := piece_covariance ht hs hc hcb i j 1 1
    (hs.mono hac hx) (hs.mono hac hy) hr hs'
  split <;> rename_i h <;> simpa [piece, inc, h] using he

omit hs in
theorem flip (h : ∃ z : ℂ, ∀ x ∈ W a, ∀ y ∈ W a, ∀ r ∈ W c, ∀ s ∈ W c,
      τ (star (inc S a b i x y) * inc S c d j r s) = z * pairing τ x y r s) :
    ∃ z : ℂ, ∀ r ∈ W c, ∀ s ∈ W c, ∀ x ∈ W a, ∀ y ∈ W a,
      τ (star (inc S c d j r s) * inc S a b i x y) = z * pairing τ r s x y := by
  obtain ⟨z,hz⟩ := h
  refine ⟨star z,?_⟩
  intro r hr s hs' x hx y hy
  have e := congrArg star (hz x hx y hy r hr s hs')
  simp only [pairing, ← ht.star_eq,star_mul,star_star] at e
  rw [e,pairing]
  ring

theorem ordered (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (hbd : b ≤ d)
    (i j : I) :
    ∃ z : ℂ, ∀ x ∈ W a, ∀ y ∈ W a, ∀ r ∈ W c, ∀ s ∈ W c,
      τ (star (inc S a b i x y) * inc S c d j r s) = z * pairing τ x y r s := by
  rcases le_total b c with hbc|hcb
  · refine ⟨0,?_⟩
    intro x hx y hy r hr s hs'
    rw [zero_mul]
    exact center ht hs hc hcd hr hs' (hs.mono hbc (ChaosInterval.mem hs ha hab hx hy))
  obtain ⟨z,hz⟩ := (le_total a c).elim (fun hac => same ht hs ha hac hcb i j)
    (fun hca => flip ht (same ht hs hc hca hab j i))
  refine ⟨z,?_⟩
  intro x hx y hy r hr s hs'
  rw [cut S c b d j, mul_add, map_add, center ht hs (ha.trans hab) hbd
    (hs.mono hcb hr) (hs.mono hcb hs') (ChaosInterval.mem hs ha hab hx hy), add_zero]
  exact hz x hx y hy r hr s hs'

theorem factor (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) (i j : I) :
    ∃ z : ℂ, ∀ x ∈ W a, ∀ y ∈ W a, ∀ r ∈ W c, ∀ s ∈ W c,
      τ (star (inc S a b i x y) * inc S c d j r s) = z * pairing τ x y r s := by
  rcases le_total b d with hbd|hdb
  · exact ordered ht hs ha hab hc hcd hbd i j
  exact flip ht (ordered ht hs hc hcd ha hab hdb j i)

end
end Microstates.ChaosCovariance
