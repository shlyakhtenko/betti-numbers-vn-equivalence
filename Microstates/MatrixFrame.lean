import Microstates.FreshPair
import Microstates.MinimalShift

namespace Microstates.MatrixFrame
open CStarAbsorption FreeConjugation WickChain Repack CutJet CutCovariance
  MinimalAction MomentClosure BoundedClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)
local notation "t" => τ.positiveMap.toLinearMap

def Frame : Prop := ∃ s : ℕ → A, Law t B s (scalar t) ∧
  (∀ n, star (s n) = s n) ∧ ∀ M : StarSubalgebra ℂ A, B ≤ M →
    (∀ n, s n ∈ M) → ∀ x, x ∈ close τ M

theorem absorb (D : Option ℕ → StarSubalgebra ℂ A) (s : ℕ → A) (p y : A) (c : ℂ)
    (free : Free t D) (hb : B ≤ D none) (hp : p ∈ B) (pp : p*p = p) (ap : star p = p)
    (mini : ∀ b ∈ B, ∃ z : ℂ, p*b*p = z • p)
    (hy : y ∈ D none) (ay : star y = y) (comm : p*y = y*p)
    (mom : ∀ k, τ.positiveMap (p * wick y (k+1)) = 0)
    (ac : star c = c) (eq : c*c = τ.positiveMap p) (ne : c ≠ 0)
    (hs : ∀ i, s i ∈ D (some i)) (hw : ∀ i, Standard t (s i))
    (sa : ∀ i, star (s i) = s i)
    (gen : ∀ M : StarSubalgebra ℂ A, B ≤ M → p*y ∈ M → (∀ n, s n ∈ M) →
      ∀ x, x ∈ close τ M) : Frame τ B := by
  let z := c • (p*y)
  let a : ℕ → A := fun n => Nat.casesOn n z s
  have az : a 0 = z := rfl
  have an (i : ℕ) : a (i+1) = s i := rfl
  have l : p*z = z := by unfold z; rw [mul_smul_comm,← mul_assoc,pp]
  have r : z*p = z := by unfold z; rw [smul_mul_assoc,mul_assoc,← comm,← mul_assoc,pp]
  have adj (i : ℕ) : star (a i) = a i := by
    cases i with
    | zero => rw [az]; unfold z; rw [star_smul,ac,star_mul,ay,ap,comm]
    | succ n => rw [an,sa]
  have m : z ∈ D none := (D none).smul_mem ((D none).mul_mem (hb hp) hy) c
  obtain ⟨law,starEq,g⟩ := MinimalShift.repack a (FreshPair.pair D) D B
    τ.normalized τ.tracial (FreshPair.group τ.normalized free) free hb hp (block pp ap)
    mini l (l.trans r.symm) m (MinimalShift.centered pp comm eq mom)
    (fun n => FreshPair.contains D n (hs n)) hs hw adj
  refine ⟨_,law,starEq,?_⟩
  intro M hm ha
  have b := (g M hm).mp ha
  apply gen M hm _ (fun n => b (n+1))
  have k : c • (p*y) ∈ M := b 0
  simpa only [inv_smul_smul₀ ne] using M.smul_mem k c⁻¹

end
end Microstates.MatrixFrame
