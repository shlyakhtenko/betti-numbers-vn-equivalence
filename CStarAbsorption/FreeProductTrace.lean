import CStarAbsorption.FreeMomentUniqueness
import Mathlib.GroupTheory.CoprodI

/-! Canonical trace on indexed free products from free canonical marginals. -/
namespace CStarAbsorption

variable {I A : Type*} {G : I → Type*} [∀ i, Group (G i)]
  [Ring A] [Algebra ℂ A]

theorem freeProduct_word_centered
    (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (r : ∀ i, G i →* A)
    (hr : ∀ i g, r i g ∈ S i)
    (ht : ∀ i g, g ≠ 1 → φ (r i g) = 0)
    (w : Monoid.CoprodI.Word G) :
    CenteredReducedWord S φ w.fstIdx (Monoid.CoprodI.lift r w.prod) := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty => simpa using (CenteredReducedWord.nil (S := S) (φ := φ))
  | cons i g w hj hg ih =>
    simpa only [Monoid.CoprodI.Word.fstIdx_cons, Monoid.CoprodI.Word.prod_cons,
      map_mul, Monoid.CoprodI.lift_of] using
      (CenteredReducedWord.cons i (r i g) (hr i g) (ht i g hg) ih hj)

theorem freeProduct_word_trace_zero
    (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (r : ∀ i, G i →* A)
    (hr : ∀ i g, r i g ∈ S i)
    (ht : ∀ i g, g ≠ 1 → φ (r i g) = 0)
    (hf : FreeFactorFamily S φ) (w : Monoid.CoprodI.Word G) (hw : w.prod ≠ 1) :
    φ (Monoid.CoprodI.lift r w.prod) = 0 := by
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty => exact False.elim (hw rfl)
  | cons i g w hj hg ih =>
    exact hf i _ (freeProduct_word_centered S φ r hr ht (.cons g w hj hg))

theorem freeProduct_trace_zero
    (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (r : ∀ i, G i →* A)
    (hr : ∀ i g, r i g ∈ S i)
    (ht : ∀ i g, g ≠ 1 → φ (r i g) = 0)
    (hf : FreeFactorFamily S φ) (g : Monoid.CoprodI G) (hg : g ≠ 1) :
    φ (Monoid.CoprodI.lift r g) = 0 := by
  classical
  have he : (Monoid.CoprodI.Word.equiv g).prod = g :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply g
  exact he ▸ freeProduct_word_trace_zero S φ r hr ht hf _ (fun h => hg (he.symm.trans h))

theorem freeProduct_canonical_trace [DecidableEq (Monoid.CoprodI G)]
    (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    (r : ∀ i, G i →* A) (hr : ∀ i g, r i g ∈ S i)
    (ht : ∀ i g, g ≠ 1 → φ (r i g) = 0)
    (hf : FreeFactorFamily S φ) (g : Monoid.CoprodI G) :
    φ (Monoid.CoprodI.lift r g) = if g = 1 then 1 else 0 := by
  by_cases hg : g = 1
  · simpa [hg] using hφ
  · exact (freeProduct_trace_zero S φ r hr ht hf g hg).trans (if_neg hg).symm

end CStarAbsorption
