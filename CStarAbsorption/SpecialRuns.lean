import CStarAbsorption.SignedBlocks
import CStarAbsorption.FreeWordWeight
import Mathlib.Data.List.Range

/-! # The alternating syllable sequence of the special prefixes -/
namespace CStarAbsorption
variable {ι : Type*}

def specialRun (a b : ι) (M k : ℕ) : ι × ℤ :=
  (if k % 2 = 0 then a else b, (specialBlockLength M (k / 2) : ℤ))

theorem specialBlockLength_pos (M j : ℕ) (hM : 1 < M) :
    0 < specialBlockLength M j := by
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

theorem specialBlockLength_strictMono (M : ℕ) (hM : 1 < M) :
    StrictMono (specialBlockLength M) := by
  intro i j hij
  exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hM hij) (by omega)

theorem specialRun_pos (a b : ι) (M k : ℕ) (hM : 1 < M) :
    0 < (specialRun a b M k).2 := by
  change (0 : ℤ) < (specialBlockLength M (k / 2) : ℤ)
  exact_mod_cast specialBlockLength_pos M (k / 2) hM

theorem specialRun_adjacent (a b : ι) (hab : a ≠ b) (M k : ℕ) :
    (specialRun a b M k).1 ≠ (specialRun a b M (k + 1)).1 := by
  unfold specialRun
  dsimp
  split_ifs <;> first | exact hab | exact Ne.symm hab | omega

theorem specialRun_injective (a b : ι) (hab : a ≠ b) (M : ℕ) (hM : 1 < M) :
    Function.Injective (specialRun a b M) := by
  intro i j he
  have hn : specialBlockLength M (i / 2) = specialBlockLength M (j / 2) := by
    have h := congrArg Prod.snd he
    change (specialBlockLength M (i / 2) : ℤ) = (specialBlockLength M (j / 2) : ℤ) at h
    exact_mod_cast h
  have hq := (specialBlockLength_strictMono M hM).injective hn
  have hg := congrArg Prod.fst he
  change (if i % 2 = 0 then a else b) = (if j % 2 = 0 then a else b) at hg
  split_ifs at hg
  · omega
  · exact False.elim (hab hg)
  · exact False.elim (hab hg.symm)
  · omega

def specialRunSegment (a b : ι) (M start count : ℕ) : List (ι × ℤ) :=
  (List.range' start count).map (specialRun a b M)

theorem specialRunSegment_chain (a b : ι) (hab : a ≠ b) (M start count : ℕ) :
    (specialRunSegment a b M start count).IsChain (fun x y => x.1 ≠ y.1) := by
  rw [specialRunSegment, List.isChain_map]
  apply (List.isChain_range' start count 1).imp
  intro i j he
  rw [he]
  exact specialRun_adjacent a b hab M i

theorem specialRunSegment_pos (a b : ι) (M start count : ℕ) (hM : 1 < M) :
    ∀ x ∈ specialRunSegment a b M start count, 0 < x.2 := by
  intro x hx
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  exact specialRun_pos a b M k hM

theorem specialRunSegment_endpoints (a b : ι) (M start n : ℕ) :
    specialRunSegment a b M start (n + 2) =
      specialRun a b M start ::
        (specialRunSegment a b M (start + 1) n ++ [specialRun a b M (start + n + 1)]) := by
  unfold specialRunSegment
  rw [List.range'_succ, List.map_cons, List.range'_1_concat,
    List.map_append, List.map_singleton]
  simp only [Nat.add_assoc, Nat.add_comm 1 n]

/-- Special syllable segments with distinct start and end positions freely generate. -/
theorem specialRunSegments_lift_injective {β : Type*}
    (a b : ι) (hab : a ≠ b) (M : ℕ) (hM : 1 < M)
    (start size : β → ℕ) (hs : Function.Injective start)
    (he : Function.Injective (fun i => start i + size i + 1)) :
    Function.Injective (FreeGroup.lift (fun i =>
      powerRunEval (specialRunSegment a b M (start i) (size i + 2)))) := by
  let f := fun i => specialRun a b M (start i)
  let t := fun i => specialRun a b M (start i + size i + 1)
  let m := fun i => specialRunSegment a b M (start i + 1) (size i)
  have hb (i : β) : powerBlockRuns f t m i =
      specialRunSegment a b M (start i) (size i + 2) :=
    (specialRunSegment_endpoints a b M (start i) (size i)).symm
  have hc (i : β) : (powerBlockRuns f t m i).IsChain (fun x y => x.1 ≠ y.1) := by
    rw [hb]
    exact specialRunSegment_chain a b hab M _ _
  have hp (i : β) : ∀ x ∈ powerBlockRuns f t m i, 0 < x.2 := by
    rw [hb]
    exact specialRunSegment_pos a b M _ _ hM
  have h := positiveBlocks_lift_injective f t m hc hp
    ((specialRun_injective a b hab M hM).comp hs)
    ((specialRun_injective a b hab M hM).comp he)
  simpa only [hb] using h

theorem specialRunSegment_append (a b : ι) (M start m n : ℕ) :
    specialRunSegment a b M start (m + n) =
      specialRunSegment a b M start m ++ specialRunSegment a b M (start + m) n := by
  simp only [specialRunSegment, ← List.range'_append_1, List.map_append]

theorem specialRun_even (a b : ι) (M n : ℕ) :
    specialRun a b M (2 * n) = (a, (specialBlockLength M n : ℤ)) := by
  simp [specialRun]

theorem specialRun_odd (a b : ι) (M n : ℕ) :
    specialRun a b M (2 * n + 1) = (b, (specialBlockLength M n : ℤ)) := by
  simp [specialRun, Nat.add_div]

theorem specialRunSegment_pair (a b : ι) (M n : ℕ) :
    specialRunSegment a b M (2 * n) 2 =
      [(a, (specialBlockLength M n : ℤ)), (b, (specialBlockLength M n : ℤ))] := by
  simp [specialRunSegment, List.range'_succ, specialRun_even, specialRun_odd]

theorem specialRunSegment_prefix (a b : ι) (M n : ℕ) :
    powerRunEval (specialRunSegment a b M 0 (2 * n)) = specialPrefix a b M n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, specialRunSegment_append,
      powerRunEval_append, ih, Nat.zero_add, specialRunSegment_pair]
    change specialPrefix a b M n * powerRunEval
      [(a, (specialBlockLength M n : ℤ)), (b, (specialBlockLength M n : ℤ))] =
      specialPrefix a b M n * FreeGroup.of a ^ specialBlockLength M n *
        FreeGroup.of b ^ specialBlockLength M n
    simp [powerRunEval, mul_assoc]

theorem specialRunSegment_halfPrefix (a b : ι) (M n : ℕ) :
    powerRunEval (specialRunSegment a b M 0 (2 * n + 1)) =
      specialHalfPrefix a b M n := by
  rw [specialRunSegment_append, powerRunEval_append, specialRunSegment_prefix]
  simp [specialRunSegment, List.range'_succ, specialRun_even, powerRunEval,
    specialHalfPrefix]

theorem specialRunSegment_difference (a b : ι) (M start count : ℕ) :
    powerRunEval (specialRunSegment a b M start count) =
      (powerRunEval (specialRunSegment a b M 0 start))⁻¹ *
        powerRunEval (specialRunSegment a b M 0 (start + count)) := by
  rw [specialRunSegment_append, powerRunEval_append, Nat.zero_add]
  simp

end CStarAbsorption
