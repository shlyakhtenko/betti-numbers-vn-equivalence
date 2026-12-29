import CStarAbsorption.AlternatingRuns

/-! # Integer powers as signed words -/
namespace CStarAbsorption
variable {ι : Type*}

def powerLetters (i : ι) : ℤ → List (ι × Bool)
  | .ofNat n => List.replicate n (i, true)
  | .negSucc n => List.replicate (n + 1) (i, false)

theorem mk_replicate_letter (a : ι × Bool) (n : ℕ) :
    FreeGroup.mk (List.replicate n a) = FreeGroup.mk [a] ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, ← FreeGroup.mul_mk, ih, pow_succ']

theorem mk_powerLetters (i : ι) (z : ℤ) :
    FreeGroup.mk (powerLetters i z) = FreeGroup.of i ^ z := by
  cases z with
  | ofNat n => simp only [powerLetters, mk_replicate_letter, FreeGroup.of, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n =>
    have hi : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    simp only [powerLetters, mk_replicate_letter, hi, zpow_negSucc, inv_pow]

theorem powerLetters_length (i : ι) (z : ℤ) :
    (powerLetters i z).length = z.natAbs := by
  cases z <;> simp [powerLetters]

theorem powerLetters_ne_nil (i : ι) (z : ℤ) (hz : z ≠ 0) :
    powerLetters i z ≠ [] := by
  intro h
  have he := powerLetters_length i z
  rw [h, List.length_nil] at he
  exact hz (Int.natAbs_eq_zero.mp he.symm)

theorem powerLetters_reduced (i : ι) (z : ℤ) :
    FreeGroup.IsReduced (powerLetters i z) := by
  cases z <;> exact List.isChain_replicate_of_rel _ (fun _ => rfl)

theorem powerLetters_generator (i : ι) (z : ℤ) (x : ι × Bool)
    (hx : x ∈ powerLetters i z) : x.1 = i := by
  cases z <;> simp only [powerLetters, List.mem_replicate] at hx <;> exact congrArg Prod.fst hx.2

def powerRunWord (l : List (ι × ℤ)) : List (ι × Bool) :=
  (l.map (fun r => powerLetters r.1 r.2)).flatten

theorem powerRunWord_reduced (l : List (ι × ℤ))
    (hn : ∀ r ∈ l, r.2 ≠ 0) (hl : l.IsChain (fun r s => r.1 ≠ s.1)) :
    FreeGroup.IsReduced (powerRunWord l) := by
  change List.IsChain _ (l.map (fun r => powerLetters r.1 r.2)).flatten
  have hnil : [] ∉ l.map (fun r => powerLetters r.1 r.2) := by
    intro h
    obtain ⟨r, hr, he⟩ := List.mem_map.mp h
    exact powerLetters_ne_nil r.1 r.2 (hn r hr) he
  apply (List.isChain_flatten hnil).mpr
  constructor
  · intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact powerLetters_reduced r.1 r.2
  · rw [List.isChain_map]
    apply hl.imp
    intro r s hrs x hx y hy he
    have hx' := powerLetters_generator r.1 r.2 x (List.mem_of_mem_getLast? hx)
    have hy' := powerLetters_generator s.1 s.2 y (List.mem_of_mem_head? hy)
    exact False.elim (hrs (hx'.symm.trans (he.trans hy')))

def powerRunEval (l : List (ι × ℤ)) : FreeGroup ι :=
  (l.map (fun r => FreeGroup.of r.1 ^ r.2)).prod

theorem mk_powerRunWord (l : List (ι × ℤ)) :
    FreeGroup.mk (powerRunWord l) = powerRunEval l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    change FreeGroup.mk (powerLetters r.1 r.2 ++ powerRunWord l) =
      FreeGroup.of r.1 ^ r.2 * powerRunEval l
    rw [← FreeGroup.mul_mk, mk_powerLetters, ih]

theorem powerRunEval_ne_one (l : List (ι × ℤ)) (hne : l ≠ [])
    (hn : ∀ r ∈ l, r.2 ≠ 0) (hl : l.IsChain (fun r s => r.1 ≠ s.1)) :
    powerRunEval l ≠ 1 := by
  classical
  intro he
  have hw : powerRunWord l = [] := by
    have h := congrArg FreeGroup.toWord ((mk_powerRunWord l).trans he)
    simpa only [FreeGroup.toWord_mk, (powerRunWord_reduced l hn hl).reduce_eq,
      FreeGroup.toWord_one] using h
  cases l with
  | nil => exact hne rfl
  | cons r l =>
    have hp : powerLetters r.1 r.2 = [] := (List.append_eq_nil_iff.mp hw).1
    exact powerLetters_ne_nil r.1 r.2 (hn r (by simp)) hp

theorem powerRunEval_merge (l r : List (ι × ℤ)) (i : ι) (a b : ℤ) :
    powerRunEval (l ++ (i, a) :: (i, b) :: r) =
      powerRunEval (l ++ (i, a + b) :: r) := by
  simp only [powerRunEval, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [zpow_add, mul_assoc]

theorem powerRun_chain_iff (l : List (ι × ℤ)) :
    l.IsChain (fun r s => r.1 ≠ s.1) ↔ (l.map Prod.fst).IsChain (· ≠ ·) :=
  (List.isChain_map Prod.fst).symm

theorem powerRun_merge_chain (l r : List (ι × ℤ)) (i : ι) (a b : ℤ)
    (hl : (l ++ [(i, a)]).IsChain (fun r s => r.1 ≠ s.1))
    (hr : ((i, b) :: r).IsChain (fun r s => r.1 ≠ s.1)) :
    (l ++ (i, a + b) :: r).IsChain (fun r s => r.1 ≠ s.1) := by
  rw [powerRun_chain_iff] at hl hr ⊢
  simp only [List.map_append, List.map_cons, List.map_nil] at hl hr ⊢
  exact List.isChain_split.mpr ⟨hl, hr⟩

theorem powerRun_merge_ne_one (l r : List (ι × ℤ)) (i : ι) (a b : ℤ)
    (hl : (l ++ [(i, a)]).IsChain (fun r s => r.1 ≠ s.1))
    (hr : ((i, b) :: r).IsChain (fun r s => r.1 ≠ s.1))
    (hnl : ∀ x ∈ l, x.2 ≠ 0) (hnr : ∀ x ∈ r, x.2 ≠ 0) (hab : a + b ≠ 0) :
    powerRunEval (l ++ (i, a) :: (i, b) :: r) ≠ 1 := by
  rw [powerRunEval_merge]
  apply powerRunEval_ne_one _ (by simp) _ (powerRun_merge_chain l r i a b hl hr)
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hnl x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact hnr x hx

end CStarAbsorption
