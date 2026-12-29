import CStarAbsorption.BlockNormalization

/-! # Inverting power runs and signed positive blocks -/
namespace CStarAbsorption
variable {ι β : Type*}

def negateRun (r : ι × ℤ) : ι × ℤ := (r.1, -r.2)

def inverseRuns (l : List (ι × ℤ)) : List (ι × ℤ) := l.reverse.map negateRun

theorem powerRunEval_inverseRuns (l : List (ι × ℤ)) :
    powerRunEval (inverseRuns l) = (powerRunEval l)⁻¹ := by
  induction l with
  | nil => simp [inverseRuns, powerRunEval]
  | cons r l ih =>
    simp only [inverseRuns, List.reverse_cons, List.map_append, List.map_singleton,
      powerRunEval_append]
    have hs : powerRunEval [negateRun r] = FreeGroup.of r.1 ^ (-r.2) := by
      simp [powerRunEval, negateRun]
    rw [hs]
    change powerRunEval (inverseRuns l) * FreeGroup.of r.1 ^ (-r.2) =
      (FreeGroup.of r.1 ^ r.2 * powerRunEval l)⁻¹
    rw [ih, mul_inv_rev, zpow_neg]

theorem inverseRuns_chain (l : List (ι × ℤ))
    (h : l.IsChain (fun x y => x.1 ≠ y.1)) :
    (inverseRuns l).IsChain (fun x y => x.1 ≠ y.1) := by
  rw [inverseRuns, List.isChain_map, List.isChain_reverse]
  exact h.imp (fun _ _ he => Ne.symm he)

theorem inverseRuns_nonzero (l : List (ι × ℤ))
    (h : ∀ x ∈ l, x.2 ≠ 0) : ∀ x ∈ inverseRuns l, x.2 ≠ 0 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact neg_ne_zero.mpr (h y (List.mem_reverse.mp hy))

def signedBlockFirst (first last : β → ι × ℤ) (b : β × Bool) : ι × ℤ :=
  cond b.2 (first b.1) (negateRun (last b.1))

def signedBlockLast (first last : β → ι × ℤ) (b : β × Bool) : ι × ℤ :=
  cond b.2 (last b.1) (negateRun (first b.1))

def signedBlockMiddle (middle : β → List (ι × ℤ)) (b : β × Bool) : List (ι × ℤ) :=
  cond b.2 (middle b.1) (inverseRuns (middle b.1))

theorem signedBlockRuns_eq (first last : β → ι × ℤ)
    (middle : β → List (ι × ℤ)) (b : β × Bool) :
    powerBlockRuns (signedBlockFirst first last) (signedBlockLast first last)
      (signedBlockMiddle middle) b =
      cond b.2 (powerBlockRuns first last middle b.1)
        (inverseRuns (powerBlockRuns first last middle b.1)) := by
  rcases b with ⟨b, s⟩
  cases s <;> simp [powerBlockRuns, signedBlockFirst, signedBlockLast,
    signedBlockMiddle, inverseRuns, List.map_append]

theorem signedBlockCompatible_of_positive
    (first last : β → ι × ℤ) (hf : ∀ b, 0 < (first b).2) (hl : ∀ b, 0 < (last b).2)
    (hfi : Function.Injective first) (hli : Function.Injective last)
    (a b : β × Bool) (hab : a.1 = b.1 → a.2 = b.2) :
    powerBlockCompatible (signedBlockFirst first last) (signedBlockLast first last) a b := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  cases s <;> cases t <;>
    simp only [powerBlockCompatible, signedBlockFirst, signedBlockLast, negateRun,
      Bool.cond_false, Bool.cond_true] at *
  · intro _ hz
    have hi := hf i
    have hj := hl j
    omega
  · intro he hz
    have hij : i = j := hfi (Prod.ext he (by linarith))
    exact Bool.noConfusion (hab hij)
  · intro he hz
    have hij : i = j := hli (Prod.ext he (by linarith))
    exact Bool.noConfusion (hab hij)
  · intro _ hz
    have hi := hl i
    have hj := hf j
    omega

/-- Positive alternating blocks freely generate when their first and last runs are injective. -/
theorem positiveBlocks_lift_injective
    (first last : β → ι × ℤ) (middle : β → List (ι × ℤ))
    (hc : ∀ b, (powerBlockRuns first last middle b).IsChain (fun x y => x.1 ≠ y.1))
    (hp : ∀ b x, x ∈ powerBlockRuns first last middle b → 0 < x.2)
    (hfi : Function.Injective first) (hli : Function.Injective last) :
    Function.Injective (FreeGroup.lift (fun b =>
      powerRunEval (powerBlockRuns first last middle b))) := by
  have hn : ∀ b x, x ∈ powerBlockRuns first last middle b → x.2 ≠ 0 :=
    fun b x hx => ne_of_gt (hp b x hx)
  apply powerBlocks_lift_injective _ (signedBlockFirst first last)
    (signedBlockLast first last) (signedBlockMiddle middle)
  · intro ⟨b, s⟩
    rw [signedBlockRuns_eq]
    cases s
    · exact inverseRuns_chain _ (hc b)
    · exact hc b
  · intro ⟨b, s⟩
    rw [signedBlockRuns_eq]
    cases s
    · exact inverseRuns_nonzero _ (hn b)
    · exact hn b
  · intro ⟨b, s⟩
    rw [signedBlockRuns_eq]
    cases s
    · exact powerRunEval_inverseRuns _
    · rfl
  · apply signedBlockCompatible_of_positive first last _ _ hfi hli
    · intro b
      exact hp b (first b) (by simp [powerBlockRuns])
    · intro b
      exact hp b (last b) (by simp [powerBlockRuns])

end CStarAbsorption
