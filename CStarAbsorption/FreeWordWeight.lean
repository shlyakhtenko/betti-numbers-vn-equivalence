import CStarAbsorption.CocycleLongWord

/-! # Integer weights of free words and the special long prefixes -/
namespace CStarAbsorption
variable {ι : Type*}

def freeWordWeight (w : ι → ℤ) (g : FreeGroup ι) : ℤ :=
  (FreeGroup.lift (fun i => Multiplicative.ofAdd (w i)) g).toAdd

theorem freeWordWeight_one (w : ι → ℤ) : freeWordWeight w 1 = 0 := by
  simp [freeWordWeight]

theorem freeWordWeight_of (w : ι → ℤ) (i : ι) : freeWordWeight w (FreeGroup.of i) = w i := by
  simp [freeWordWeight]

theorem freeWordWeight_mul (w : ι → ℤ) (g h : FreeGroup ι) :
    freeWordWeight w (g * h) = freeWordWeight w g + freeWordWeight w h := by
  simp [freeWordWeight]

theorem freeWordWeight_inv (w : ι → ℤ) (g : FreeGroup ι) :
    freeWordWeight w g⁻¹ = -freeWordWeight w g := by
  simp [freeWordWeight]

theorem freeWordWeight_pow (w : ι → ℤ) (g : FreeGroup ι) (n : ℕ) :
    freeWordWeight w (g ^ n) = (n : ℤ) * freeWordWeight w g := by
  induction n with
  | zero => simp [freeWordWeight_one]
  | succ n ih => rw [pow_succ, freeWordWeight_mul, ih]; push_cast; ring

def specialBlockLength (M j : ℕ) : ℕ := (M - 1) * M ^ j

def specialPrefix (a b : ι) (M n : ℕ) : FreeGroup ι :=
  cocycleLongWord (FreeGroup.of a) (FreeGroup.of b) (specialBlockLength M) n

def specialHalfPrefix (a b : ι) (M n : ℕ) : FreeGroup ι :=
  specialPrefix a b M n * FreeGroup.of a ^ specialBlockLength M n

theorem specialBlockLength_cast (M j : ℕ) (hM : 1 ≤ M) :
    (specialBlockLength M j : ℤ) = ((M : ℤ) - 1) * (M : ℤ) ^ j := by
  simp [specialBlockLength, Nat.cast_sub hM]

theorem specialPrefix_weight (w : ι → ℤ) (a b : ι) (M n : ℕ) (hM : 1 ≤ M) :
    freeWordWeight w (specialPrefix a b M n) = ((M : ℤ) ^ n - 1) * (w a + w b) := by
  induction n with
  | zero => simp [specialPrefix, cocycleLongWord, freeWordWeight_one]
  | succ n ih =>
    change freeWordWeight w (specialPrefix a b M n *
      FreeGroup.of a ^ specialBlockLength M n * FreeGroup.of b ^ specialBlockLength M n) = _
    rw [freeWordWeight_mul, freeWordWeight_mul, ih, freeWordWeight_pow, freeWordWeight_pow,
      freeWordWeight_of, freeWordWeight_of, specialBlockLength_cast M n hM, pow_succ]
    ring

theorem specialHalfPrefix_weight (w : ι → ℤ) (a b : ι) (M n : ℕ) (hM : 1 ≤ M) :
    freeWordWeight w (specialHalfPrefix a b M n) =
      ((M : ℤ) ^ (n + 1) - 1) * w a + ((M : ℤ) ^ n - 1) * w b := by
  rw [specialHalfPrefix, freeWordWeight_mul, specialPrefix_weight w a b M n hM,
    freeWordWeight_pow, freeWordWeight_of, specialBlockLength_cast M n hM, pow_succ]
  ring

theorem specialBlockLength_eq_difference (M j : ℕ) :
    specialBlockLength M j = M ^ (j + 1) - M ^ j := by
  unfold specialBlockLength
  rw [Nat.sub_mul, pow_succ]
  simp [Nat.mul_comm]

theorem specialPrefix_ne_one (a b : ι) (M n : ℕ) (hM : 1 < M) (hn : 0 < n) :
    specialPrefix a b M n ≠ 1 := by
  intro he
  have hw := specialPrefix_weight (fun _ => 1) a b M n hM.le
  rw [he, freeWordWeight_one] at hw
  have hp : (1 : ℤ) < (M : ℤ) ^ n := one_lt_pow₀ (by exact_mod_cast hM) (by omega)
  norm_num at hw
  omega

theorem specialHalfPrefix_ne_one (a b : ι) (M n : ℕ) (hM : 1 < M) :
    specialHalfPrefix a b M n ≠ 1 := by
  intro he
  have hw := specialHalfPrefix_weight (fun _ => 1) a b M n hM.le
  rw [he, freeWordWeight_one] at hw
  have hp : (1 : ℤ) < (M : ℤ) ^ (n + 1) := one_lt_pow₀ (by exact_mod_cast hM) (by omega)
  have hp0 : (0 : ℤ) < (M : ℤ) ^ n := pow_pos (by exact_mod_cast (lt_trans Nat.zero_lt_one hM)) _
  norm_num at hw
  omega

noncomputable def freeGeneratorExponent (i : ι) (g : FreeGroup ι) : ℤ := by
  classical
  exact freeWordWeight (fun j => if j = i then 1 else 0) g

theorem specialPrefix_exponent_a (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 ≤ M) :
    freeGeneratorExponent a (specialPrefix a b M n) = (M : ℤ) ^ n - 1 := by
  classical
  unfold freeGeneratorExponent
  rw [specialPrefix_weight _ a b M n hM]
  simp [Ne.symm hab]

theorem specialPrefix_exponent_b (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 ≤ M) :
    freeGeneratorExponent b (specialPrefix a b M n) = (M : ℤ) ^ n - 1 := by
  classical
  unfold freeGeneratorExponent
  rw [specialPrefix_weight _ a b M n hM]
  simp [hab]

theorem specialHalfPrefix_exponent_a (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 ≤ M) :
    freeGeneratorExponent a (specialHalfPrefix a b M n) = (M : ℤ) ^ (n + 1) - 1 := by
  classical
  unfold freeGeneratorExponent
  rw [specialHalfPrefix_weight _ a b M n hM]
  simp [Ne.symm hab]

theorem specialHalfPrefix_exponent_b (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 ≤ M) :
    freeGeneratorExponent b (specialHalfPrefix a b M n) = (M : ℤ) ^ n - 1 := by
  classical
  unfold freeGeneratorExponent
  rw [specialHalfPrefix_weight _ a b M n hM]
  simp [hab]

end CStarAbsorption
