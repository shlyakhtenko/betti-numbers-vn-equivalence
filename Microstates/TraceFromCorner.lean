import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Complex.Basic

/-! Recover all trace moments from the old algebra and the corner moments. -/
namespace Microstates.TraceFromCorner
variable {R : Type} [Ring R] [Algebra ℂ R] {p : R} {P U : Subalgebra ℂ R} {N : Set R}
    {φ ψ : R →ₗ[ℂ] ℂ}

theorem cycle (t : R →ₗ[ℂ] ℂ) (ht : ∀ x y, t (x*y) = t (y*x))
    {n : R} (hn : p*n = n ∧ n*p = n) (a w : R) :
    t (a*(n*w)) = t (p*(n*(p*(w*a)*p))) := by
  rw [← mul_assoc p n,hn.1,← mul_assoc n,← mul_assoc n,hn.2,ht _ p,
    ← mul_assoc p n,hn.1,ht a,mul_assoc]

theorem recover (ht : ∀ x y, φ (x*y) = φ (y*x)) (hs : ∀ x y, ψ (x*y) = ψ (y*x))
    (hold : ∀ x ∈ P, φ x = ψ x) (hc : ∀ x ∈ U, φ (p*x) = ψ (p*x))
    (hp : ∀ x ∈ P, p*x*p ∈ U) (hn : ∀ x ∈ N, x ∈ U ∧ p*x = x ∧ x*p = x)
    {z : R} (hz : z ∈ Algebra.adjoin ℂ ((P : Set R) ∪ N)) : φ z = ψ z := by
  change z ∈ (Algebra.adjoin ℂ ((P : Set R) ∪ N)).toSubmodule at hz
  rw [Algebra.adjoin_eq_span] at hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ e f => rw [map_add,map_add,e,f]
  | smul _ _ _ e => rw [map_smul,map_smul,e]
  | mem w hw =>
    change w ∈ Submonoid.closure ((P : Set R) ∪ N) at hw
    suffices h : (∀ a ∈ P, φ (a*w) = ψ (a*w)) ∧
        (∀ a ∈ P, ∀ b ∈ P, p*(a*w*b)*p ∈ U) by simpa using h.1 1 P.one_mem
    induction hw using Submonoid.closure_induction_left with
    | one =>
      constructor
      · intro a ha; rw [mul_one]; exact hold a ha
      · intro a ha b hb; rw [mul_one]; exact hp _ (P.mul_mem ha hb)
    | mul_left x hx w _ ih =>
      rcases hx with hx | hx
      · constructor
        · intro a ha; rw [← mul_assoc]; exact ih.1 _ (P.mul_mem ha hx)
        · intro a ha b hb; rw [← mul_assoc a]; exact ih.2 _ (P.mul_mem ha hx) b hb
      obtain ⟨xu,xl,xr⟩ := hn _ hx
      constructor
      · intro a ha
        rw [cycle φ ht ⟨xl,xr⟩,cycle ψ hs ⟨xl,xr⟩]
        apply hc
        apply U.mul_mem xu
        simpa using ih.2 1 P.one_mem a ha
      · intro a ha b hb
        have e := U.mul_mem (U.mul_mem (hp a ha) xu) (ih.2 1 P.one_mem b hb)
        rw [one_mul,mul_assoc (p*a) p x,xl,← mul_assoc _ _ p,← mul_assoc _ p, mul_assoc (p*a) x p,xr] at e
        simpa only [mul_assoc] using e

end Microstates.TraceFromCorner
