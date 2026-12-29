import CStarAbsorption.SpecialRuns
import CStarAbsorption.TriangularGenerators

/-! # Freeness of prefixes separated by at least two syllables -/
namespace CStarAbsorption
variable {ι : Type*} {n : ℕ}

theorem specialPrefixCuts_lift_injective
    (a b : ι) (hab : a ≠ b) (M : ℕ) (hM : 1 < M)
    (cut : Fin (n + 2) → ℕ) (hzero : cut 0 = 0) (hc : StrictMono cut)
    (hgap : ∀ i : Fin (n + 1), cut i.castSucc + 2 ≤ cut i.succ) :
    Function.Injective (FreeGroup.lift (fun i : Fin (n + 1) =>
      powerRunEval (specialRunSegment a b M 0 (cut i.succ)))) := by
  let start := fun i : Fin (n + 1) => cut i.castSucc
  let size := fun i : Fin (n + 1) => cut i.succ - cut i.castSucc - 2
  have hlen (i : Fin (n + 1)) : start i + (size i + 2) = cut i.succ := by
    dsimp [start, size]
    have h := hgap i
    omega
  have hs : Function.Injective start := by
    intro i j he
    exact Fin.castSucc_injective _ (hc.injective he)
  have he : Function.Injective (fun i => start i + size i + 1) := by
    intro i j hij
    change start i + size i + 1 = start j + size j + 1 at hij
    have hci : cut i.succ = cut j.succ := by
      have hi := hlen i
      have hj := hlen j
      omega
    exact Fin.succ_injective _ (hc.injective hci)
  have hf := specialRunSegments_lift_injective a b hab M hM start size hs he
  let v := fun i : Fin (n + 1) =>
    powerRunEval (specialRunSegment a b M 0 (cut i.succ))
  have hd (i : Fin (n + 1)) :
      powerRunEval (specialRunSegment a b M (start i) (size i + 2)) =
        finConsecutiveDifference v i := by
    rw [specialRunSegment_difference, hlen]
    induction i using Fin.induction with
    | zero =>
      simp [start, hzero, specialRunSegment, powerRunEval, finConsecutiveDifference_zero, v]
    | succ i ih => rfl
  have hdf : (fun i => powerRunEval
      (specialRunSegment a b M (start i) (size i + 2))) = finConsecutiveDifference v :=
    funext hd
  rw [hdf] at hf
  exact (finConsecutiveDifference_lift_injective_iff v).mp hf

theorem specialSeparatedPositions_lift_injective
    (a b : ι) (hab : a ≠ b) (M : ℕ) (hM : 1 < M)
    (pos : Fin (n + 1) → ℕ) (hfirst : 2 ≤ pos 0)
    (hgap : ∀ i : Fin n, pos i.castSucc + 2 ≤ pos i.succ) :
    Function.Injective (FreeGroup.lift (fun i =>
      powerRunEval (specialRunSegment a b M 0 (pos i)))) := by
  let cut : Fin (n + 2) → ℕ := Fin.cases 0 pos
  have hcutgap (i : Fin (n + 1)) : cut i.castSucc + 2 ≤ cut i.succ := by
    induction i using Fin.induction with
    | zero => exact hfirst
    | succ i ih => exact hgap i
  have hc : StrictMono cut := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    have h := hcutgap i
    omega)
  exact specialPrefixCuts_lift_injective a b hab M hM cut rfl hc hcutgap

def specialPrefixPosition (j : ℕ) (half : Bool) : ℕ := 2 * j + cond half 1 0

theorem specialPrefixPosition_eval (a b : ι) (M j : ℕ) (half : Bool) :
    powerRunEval (specialRunSegment a b M 0 (specialPrefixPosition j half)) =
      cond half (specialHalfPrefix a b M j) (specialPrefix a b M j) := by
  cases half
  · simpa only [specialPrefixPosition, Bool.cond_false, Nat.add_zero] using
      specialRunSegment_prefix a b M j
  · exact specialRunSegment_halfPrefix a b M j

/-- The good separated selections of full and half prefixes freely generate. -/
theorem specialSeparatedPrefixes_lift_injective
    (a b : ι) (hab : a ≠ b) (M : ℕ) (hM : 1 < M)
    (j : Fin (n + 1) → ℕ) (half : Fin (n + 1) → Bool) (hfirst : 2 ≤ j 0)
    (hgap : ∀ i : Fin n, j i.castSucc + 2 ≤ j i.succ) :
    Function.Injective (FreeGroup.lift (fun i =>
      cond (half i) (specialHalfPrefix a b M (j i)) (specialPrefix a b M (j i)))) := by
  have hp : 2 ≤ specialPrefixPosition (j 0) (half 0) := by
    unfold specialPrefixPosition
    cases half 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
  have hg (i : Fin n) : specialPrefixPosition (j i.castSucc) (half i.castSucc) + 2 ≤
      specialPrefixPosition (j i.succ) (half i.succ) := by
    have h := hgap i
    unfold specialPrefixPosition
    cases half i.castSucc <;> cases half i.succ <;>
      simp only [Bool.cond_false, Bool.cond_true] <;> omega
  have h := specialSeparatedPositions_lift_injective a b hab M hM
    (fun i => specialPrefixPosition (j i) (half i)) hp hg
  simpa only [specialPrefixPosition_eval] using h

end CStarAbsorption
