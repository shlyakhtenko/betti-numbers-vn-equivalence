import Microstates.CountableWick

namespace Microstates.FreeNoise
open Monoid FreeConjugation CStarAbsorption WordAAP CanonicalTrace Complementation
open scoped ComplexOrder Classical
noncomputable section
variable {I : Type} (D : Option I → Type) [∀ i, Group (D i)]

def letter (i : Option I) : D i →* CoprodI D := CoprodI.of
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
    (v : CoprodI D →* unitary A) (B : Option I → StarSubalgebra ℂ A)
local notation "t" => (τ.positiveMap)
local notation "U" => (fun g => (v g : A))

theorem test (hd : ∀ i, denseIn τ (v.comp (letter D i)) (B i))
    (hv : ∀ g, g ≠ 1 → t (U g) = 0) :
    Free (τ.positiveMap.toLinearMap) B := by
  have mul (g h : CoprodI D) : U (g*h) = U g * U h :=
    congrArg Subtype.val (map_mul v g h)
  have step (i : Option I) (a : D i) (ha : a ≠ 1) (g : CoprodI D)
      (hg : CoprodHead.head g⁻¹ ≠ some i) : CoprodHead.head (g * letter D i a)⁻¹ = some i := by
    rw [mul_inv_rev,← map_inv]
    exact CoprodHead.prepend (D := D) (i := i) _ (inv_ne_one.mpr ha) _ hg
  have tr (i : Option I) (a : D i) (ha : a ≠ 1) :
      t ((v.comp (letter D i)) a).val = 0 := by
    apply hv
    intro e
    have h := CoprodHead.prepend (D := D) (i := i) a ha 1 (by rw [CoprodHead.empty]; simp)
    change CoprodHead.head (letter D i a * 1) = some i at h
    rw [mul_one,e,CoprodHead.empty] at h
    contradiction
  have aux {i x} (h : Reduced τ.positiveMap.toLinearMap B i x) :
      ∀ g, CoprodHead.head g⁻¹ ≠ some i → t (U g * x) = 0 := by
    induction h with
    | @single i x hx tx =>
      intro g hg
      refine AlternatingTrace.centered τ _ (hd i) hx tx (tr i) _ ?_
      intro a ha
      change t (U g * U (letter D i a)) = 0
      rw [← mul]
      apply hv
      intro e
      have hh := step i a ha g hg
      rw [e,inv_one,CoprodHead.empty] at hh
      contradiction
    | @cons i j x y hx tx hij _ ih =>
      intro g hg
      rw [← mul_assoc,τ.tracial,← mul_assoc]
      refine AlternatingTrace.centered τ _ (hd i) hx tx (tr i) _ ?_
      intro a ha
      change t (y * U g * U (letter D i a)) = 0
      rw [mul_assoc,← mul,τ.tracial]
      exact ih _ (by rw [step i a ha g hg]; exact fun e => hij (Option.some.inj e))
  intro i x h
  have e := aux h 1 (by rw [inv_one,CoprodHead.empty]; simp)
  change t ((v 1).val * x) = 0 at e
  rw [map_one] at e
  change t (1 * x) = 0 at e
  rw [one_mul] at e
  exact e

end
end Microstates.FreeNoise
