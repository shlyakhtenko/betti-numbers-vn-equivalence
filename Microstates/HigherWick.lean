import Microstates.AbelianShift

/-! Higher Wick tests follow from the first Schwinger–Dyson identity. -/
namespace Microstates.HigherWick
open CutJet CutCovariance WickChain JetLinear
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ} {B : Set A} {s : ℕ → A}

theorem comm (x : A) (n : ℕ) : wick x n * x = x * wick x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wick]
  | one => rfl
  | more n a b => rw [wick, sub_mul, mul_assoc, b, a, mul_sub]

theorem bi (τ : A →ₗ[ℂ] ℂ) : Bi (scalar τ) := by
  constructor <;> intros <;> simp [scalar] <;> ring

theorem linear {x : A} {d : Cuts A} (j : Jet B s (scalar τ) x d) : Bi d := by
  induction j with
  | base _ => exact JetLinear.zero
  | letter m => exact (bi τ).single m
  | add _ _ a b => exact a.add b
  | sub _ _ a b => simpa only [neg_one_smul, sub_eq_add_neg] using a.add (b.scale (-1))
  | smul c _ a => exact a.scale c
  | mul _ _ a b => exact a.product b _ _

theorem higher (u : τ 1 = 1) (one : 1 ∈ B) (law : Law τ B s (scalar τ)) (n k : ℕ) :
    ∀ ⦃x d⦄, Jet B s (scalar τ) x d → τ (wick (s n) (k+1)*x) = d n (wick (s n) k) 1 := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro x d j
    exact law j n
  | one =>
    intro x d j
    have e := law (.mul (.letter n) j) n
    simp only [prod, atom, if_true, scalar, mul_one, one_mul, u] at e
    change τ ((s n*s n - 1)*x) = d n (s n) 1
    rw [sub_mul, one_mul, map_sub, mul_assoc, e]
    abel
  | more k a b =>
    intro x d j
    have z : τ (wick (s n) (k+1)) = 0 := by simpa using a (.base one)
    have e := b (.mul (.letter n) j)
    rw [prod, atom, if_pos rfl, scalar, z, zero_mul, zero_add, comm, recurrence,
      (linear j).addL] at e
    rw [wick, ← comm, sub_mul, map_sub, mul_assoc, e, a j, add_sub_cancel_right]

theorem standard (u : τ 1 = 1) (one : 1 ∈ B) (law : Law τ B s (scalar τ)) (n : ℕ) :
    Standard τ (s n) := by
  intro k
  simpa using higher u one law n k (.base one)

end
end Microstates.HigherWick
