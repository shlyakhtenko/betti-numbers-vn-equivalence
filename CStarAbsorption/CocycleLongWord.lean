import CStarAbsorption.FreeCocycle

/-! # Telescoping the cocycle along alternating positive blocks -/
namespace CStarAbsorption
variable {ι V : Type*} [AddCommGroup V]

def cocycleLongWord (a b : FreeGroup ι) (r : ℕ → ℕ) : ℕ → FreeGroup ι
  | 0 => 1
  | n + 1 => cocycleLongWord a b r n * a ^ r n * b ^ r n

/-- This is the algebraic identity c(w_m)=R_m x, before choosing block lengths. -/
theorem freeCocycle_longWord (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (a b : FreeGroup ι) (x : V)
    (ha : freeCocycle ρ v a = x - ρ a x) (hb : freeCocycle ρ v b = 0)
    (r : ℕ → ℕ) (m : ℕ) :
    freeCocycle ρ v (cocycleLongWord a b r m) =
      ∑ j ∈ Finset.range m,
        (ρ (cocycleLongWord a b r j) x - ρ (cocycleLongWord a b r j * a ^ r j) x) := by
  induction m with
  | zero => simp [cocycleLongWord, freeCocycle_one]
  | succ m ih =>
    rw [cocycleLongWord, freeCocycle_mul, freeCocycle_pow_of_zero ρ v b hb,
      map_zero, add_zero, freeCocycle_mul, ih,
      freeCocycle_pow_of_coboundary ρ v a x ha, map_sub, Finset.sum_range_succ]
    have he : ρ (cocycleLongWord a b r m) (ρ (a ^ r m) x) =
        ρ (cocycleLongWord a b r m * a ^ r m) x := by rw [map_mul]; rfl
    rw [he]

end CStarAbsorption
