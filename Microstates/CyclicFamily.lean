import Microstates.CoprodHead
import Microstates.AlternatingTrace
import Microstates.RegularBase
import Microstates.FreeConjugation

namespace Microstates.CyclicFamily
open Monoid FreeConjugation CStarAbsorption WordAAP CanonicalTrace Complementation
open scoped ComplexOrder
noncomputable section
open scoped Classical
abbrev F := FreeGroup ℕ
abbrev Z := Multiplicative ℤ

def decode : ℕ → Option ℕ
  | 0 => none
  | n+1 => some n

def encode : Option ℕ → ℕ
  | none => 0
  | some n => n+1

def letter (i : Option ℕ) : Z →* F := zpowersHom F (FreeGroup.of (encode i))

def block (i : Option ℕ) : Z →* CoprodI (fun _ : Option ℕ => Z) :=
  CoprodI.of (M := fun _ : Option ℕ => Z) (i := i)

def project : F →* CoprodI (fun _ : Option ℕ => Z) :=
  FreeGroup.lift fun n => block (decode n) (Multiplicative.ofAdd 1)

theorem project_letter (i : Option ℕ) (x : Z) : project (letter i x) = block i x := by
  change project (FreeGroup.of (encode i) ^ x.toAdd) = _
  have e : decode (encode i) = i := by cases i <;> rfl
  rw [map_zpow, project, FreeGroup.lift_apply_of, e, ← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

def color (g : F) := CoprodHead.head (project g)

theorem empty : color 1 = none := by rw [color, map_one, CoprodHead.empty]

theorem shift (i : Option ℕ) (x : Z) (hx : x ≠ 1) (g : F)
    (hg : color g ≠ some i) : color (letter i x * g) = some i := by
  rw [color, map_mul, project_letter]
  exact CoprodHead.prepend (D := fun _ : Option ℕ => Z) (i := i) x hx (project g) hg

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
    (v : F →* unitary A) (B : Option ℕ → StarSubalgebra ℂ A)
local notation "t" => (τ.positiveMap)
local notation "U" => (fun g => (v g : A))

theorem test (hd : ∀ i, denseIn τ (v.comp (letter i)) (B i))
    (hv : ∀ g, g ≠ 1 → t (U g) = 0) :
    Free (τ.positiveMap.toLinearMap) B := by
  have mul (g h : F) : U (g*h) = U g * U h :=
    congrArg Subtype.val (map_mul v g h)
  have step (i : Option ℕ) (a : Z) (ha : a ≠ 1) (g : F)
      (hg : color g⁻¹ ≠ some i) : color (g * letter i a)⁻¹ = some i := by
    rw [mul_inv_rev,← map_inv]
    exact shift _ _ (inv_ne_one.mpr ha) _ hg
  have tr (i : Option ℕ) (a : Z) (ha : a ≠ 1) :
      t ((v.comp (letter i)) a).val = 0 := by
    apply hv
    intro e
    have h := shift i a ha 1 (by rw [empty]; simp)
    rw [mul_one,e,empty] at h
    contradiction
  have aux {i x} (h : Reduced τ.positiveMap.toLinearMap B i x) :
      ∀ g, color g⁻¹ ≠ some i → t (U g * x) = 0 := by
    induction h with
    | @single i x hx tx =>
      intro g hg
      refine AlternatingTrace.centered τ _ (hd i) hx tx (tr i) _ ?_
      intro a ha
      change t (U g * U (letter i a)) = 0
      rw [← mul]
      apply hv
      intro e
      have hh := step i a ha g hg
      rw [e,inv_one,empty] at hh
      contradiction
    | @cons i j x y hx tx hij _ ih =>
      intro g hg
      rw [← mul_assoc,τ.tracial,← mul_assoc]
      refine AlternatingTrace.centered τ _ (hd i) hx tx (tr i) _ ?_
      intro a ha
      change t (y * U g * U (letter i a)) = 0
      rw [mul_assoc,← mul,τ.tracial]
      exact ih _ (by rw [step i a ha g hg]; exact fun e => hij (Option.some.inj e))
  intro i x h
  have e := aux h 1 (by rw [inv_one,empty]; simp)
  change t ((v 1).val * x) = 0 at e
  rw [map_one] at e
  change t (1 * x) = 0 at e
  rw [one_mul] at e
  exact e

end
end Microstates.CyclicFamily
