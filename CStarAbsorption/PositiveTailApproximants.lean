import CStarAbsorption.PositiveResolventEnvelope
import Mathlib.Order.Interval.Finset.Nat

/-! Positive interval-tail approximants and their two order directions. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def positiveTailApprox (a : ℕ → B) (n m : ℕ) : B :=
  positiveResolventEnvelope (∑ i ∈ Finset.Ico n m, a i)

theorem positiveTailApprox_nonneg (a : ℕ → B) (n m : ℕ) :
    0 ≤ positiveTailApprox a n m := positiveResolventEnvelope_nonneg _

theorem positiveTailApprox_norm_le (a : ℕ → B) (n m : ℕ) :
    ‖positiveTailApprox a n m‖ ≤ 1 := positiveResolventEnvelope_norm_le _

theorem positiveTailApprox_mono (a : ℕ → B) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    Monotone (positiveTailApprox a n) :=
  fun _ _ h => positiveResolventEnvelope_sum_mono a _ _
    (Finset.Ico_subset_Ico_right h) (fun i _ => ha i)

theorem positiveTailApprox_antitone (a : ℕ → B) (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    Antitone (fun n => positiveTailApprox a n m) :=
  fun _ _ h => positiveResolventEnvelope_sum_mono a _ _
    (Finset.Ico_subset_Ico_left h) (fun i _ => ha i)

theorem positiveTailApprox_dominates (a : ℕ → B) (ha : ∀ i, 0 ≤ a i)
    (n i m : ℕ) (hni : n ≤ i) (him : i < m) (hnorm : ‖a i‖ ≤ 1) :
    a i ≤ positiveTailApprox a n m + positiveTailApprox a n m :=
  positiveResolventEnvelope_sum_dominates a _ (fun j _ => ha j) i
    (Finset.mem_Ico.mpr ⟨hni, him⟩) hnorm

end CStarAbsorption
