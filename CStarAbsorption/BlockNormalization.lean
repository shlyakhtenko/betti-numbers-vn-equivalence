import CStarAbsorption.PowerRuns

/-! # Normalization at successive block boundaries -/
namespace CStarAbsorption
variable {ι : Type*}

theorem powerRunEval_append (l r : List (ι × ℤ)) :
    powerRunEval (l ++ r) = powerRunEval l * powerRunEval r := by
  simp only [powerRunEval, List.map_append, List.prod_append]

/-- Appending a block with distinct endpoint positions preserves its last run. -/
theorem powerRun_append_normalize (l r : List (ι × ℤ)) (a b d : ι × ℤ)
    (hl : (l ++ [a]).IsChain (fun x y => x.1 ≠ y.1))
    (hr : (b :: (r ++ [d])).IsChain (fun x y => x.1 ≠ y.1))
    (hnl : ∀ x ∈ l ++ [a], x.2 ≠ 0)
    (hnr : ∀ x ∈ b :: (r ++ [d]), x.2 ≠ 0)
    (hab : a.1 = b.1 → a.2 + b.2 ≠ 0) :
    ∃ q : List (ι × ℤ),
      (q ++ [d]).IsChain (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ q ++ [d], x.2 ≠ 0) ∧
      powerRunEval (q ++ [d]) =
        powerRunEval (l ++ [a]) * powerRunEval (b :: (r ++ [d])) ∧
      l.length + r.length + 2 ≤ (q ++ [d]).length := by
  classical
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  by_cases he : i = j
  · subst j
    refine ⟨l ++ (i, u + v) :: r, ?_⟩
    simp only [List.append_assoc, List.cons_append]
    refine ⟨powerRun_merge_chain l (r ++ [d]) i u v hl hr, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hnl x (List.mem_append_left _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hab rfl
        · exact hnr x (List.mem_cons_of_mem _ hx)
    · rw [← powerRunEval_merge l (r ++ [d]) i u v, ← powerRunEval_append]
      simp only [List.append_assoc, List.singleton_append]
    · simp only [List.length_append, List.length_cons]
      omega

  · refine ⟨l ++ (i,u) :: (j,v) :: r, ?_⟩
    simp only [List.append_assoc, List.cons_append]
    refine ⟨List.isChain_append_cons_cons.mpr ⟨hl, he, hr⟩, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hnl x (List.mem_append_left _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hnl (i,u) (by simp)
        · exact hnr x hx
    · rw [← powerRunEval_append]
      simp only [List.append_assoc, List.singleton_append]
    · simp only [List.length_append, List.length_cons]
      omega


variable {β : Type*}

def powerBlockRuns (first last : β → ι × ℤ) (middle : β → List (ι × ℤ))
    (b : β) : List (ι × ℤ) := first b :: (middle b ++ [last b])

def powerBlockCompatible (first last : β → ι × ℤ) (a b : β) : Prop :=
  (last a).1 = (first b).1 → (last a).2 + (first b).2 ≠ 0

theorem powerBlocks_acc_ne_one
    (first last : β → ι × ℤ) (middle : β → List (ι × ℤ))
    (hc : ∀ b, (powerBlockRuns first last middle b).IsChain (fun x y => x.1 ≠ y.1))
    (hn : ∀ b x, x ∈ powerBlockRuns first last middle b → x.2 ≠ 0)
    (rest : List β) (prev : β) (acc : List (ι × ℤ))
    (hrest : (prev :: rest).IsChain (powerBlockCompatible first last))
    (ha : (acc ++ [last prev]).IsChain (fun x y => x.1 ≠ y.1))
    (han : ∀ x ∈ acc ++ [last prev], x.2 ≠ 0) :
    powerRunEval (acc ++ [last prev]) *
      (rest.map (fun b => powerRunEval (powerBlockRuns first last middle b))).prod ≠ 1 := by
  induction rest generalizing prev acc with
  | nil =>
    simpa using powerRunEval_ne_one (acc ++ [last prev]) (by simp) han ha
  | cons b rest ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hrest
    obtain ⟨q, hq, hqn, hqe, _⟩ := powerRun_append_normalize acc (middle b)
      (last prev) (first b) (last b) ha (hc b) han (hn b) hab
    have h := ih b q htail hq hqn
    simpa only [List.map_cons, List.prod_cons, hqe, mul_assoc] using h

/-- Compatible alternating blocks with at least two run positions have nontrivial products. -/
theorem powerBlocks_ne_one
    (first last : β → ι × ℤ) (middle : β → List (ι × ℤ))
    (hc : ∀ b, (powerBlockRuns first last middle b).IsChain (fun x y => x.1 ≠ y.1))
    (hn : ∀ b x, x ∈ powerBlockRuns first last middle b → x.2 ≠ 0)
    (blocks : List β) (hne : blocks ≠ [])
    (hb : blocks.IsChain (powerBlockCompatible first last)) :
    (blocks.map (fun b => powerRunEval (powerBlockRuns first last middle b))).prod ≠ 1 := by
  cases blocks with
  | nil => exact False.elim (hne rfl)
  | cons b rest =>
    simpa only [List.map_cons, List.prod_cons, List.cons_append, powerBlockRuns] using
      powerBlocks_acc_ne_one first last middle hc hn rest b (first b :: middle b) hb
        (by simpa only [List.cons_append, powerBlockRuns] using hc b)
        (by simpa only [List.cons_append, powerBlockRuns] using hn b)

/-- A block normal form criterion for a family to freely generate. -/
theorem powerBlocks_lift_injective
    (z : β → FreeGroup ι)
    (first last : β × Bool → ι × ℤ) (middle : β × Bool → List (ι × ℤ))
    (hc : ∀ b, (powerBlockRuns first last middle b).IsChain (fun x y => x.1 ≠ y.1))
    (hn : ∀ b x, x ∈ powerBlockRuns first last middle b → x.2 ≠ 0)
    (hv : ∀ b, powerRunEval (powerBlockRuns first last middle b) =
      cond b.2 (z b.1) (z b.1)⁻¹)
    (hcompat : ∀ a b : β × Bool, (a.1 = b.1 → a.2 = b.2) →
      powerBlockCompatible first last a b) :
    Function.Injective (FreeGroup.lift z) := by
  classical
  apply (injective_iff_map_eq_one (FreeGroup.lift z)).mpr
  intro g hg
  by_contra hne
  have hw : g.toWord ≠ [] := fun he => hne (FreeGroup.toWord_eq_nil_iff.mp he)
  have h := powerBlocks_ne_one first last middle hc hn g.toWord hw
    ((FreeGroup.isReduced_toWord (x := g)).imp (fun a b hab => hcompat a b hab))
  apply h
  simp_rw [hv]
  rw [← FreeGroup.lift_mk, FreeGroup.mk_toWord]
  exact hg

end CStarAbsorption
