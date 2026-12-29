import FreeComplements.Group.IncrementBoundary

/-! # P01: suffix-preserving normalization and the block accumulator induction -/

namespace FreeComplements
open CStarAbsorption
variable {I : Type*}

theorem powerRun_boundary_normalize_suffix (l r tail : List (I × ℤ)) (a b : I × ℤ)
    (hl : (l ++ [a]).IsChain (fun x y => x.1 ≠ y.1))
    (hr : (b :: (r ++ tail)).IsChain (fun x y => x.1 ≠ y.1))
    (hnl : ∀ x ∈ l ++ [a], x.2 ≠ 0)
    (hnr : ∀ x ∈ b :: (r ++ tail), x.2 ≠ 0)
    (hab : a.1 = b.1 → a.2 + b.2 ≠ 0) :
    ∃ q : List (I × ℤ),
      (q ++ tail).IsChain (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ q ++ tail, x.2 ≠ 0) ∧
      powerRunEval (q ++ tail) = powerRunEval (l ++ [a]) * powerRunEval (b :: (r ++ tail)) := by
  classical
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  by_cases he : i = j
  · subst j
    refine ⟨l ++ (i, u + v) :: r, ?_⟩
    simp only [List.append_assoc, List.cons_append]
    refine ⟨powerRun_merge_chain l (r ++ tail) i u v hl hr, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hnl x (List.mem_append_left _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hab rfl
        · exact hnr x (List.mem_cons_of_mem _ hx)
    · rw [← powerRunEval_merge l (r ++ tail) i u v, ← powerRunEval_append]
      simp only [List.append_assoc, List.singleton_append]
  · refine ⟨l ++ (i, u) :: (j, v) :: r, ?_⟩
    simp only [List.append_assoc, List.cons_append]
    refine ⟨List.isChain_append_cons_cons.mpr ⟨hl, he, hr⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hnl x (List.mem_append_left _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hnl (i, u) (by simp)
        · exact hnr x hx
    · rw [← powerRunEval_append]
      simp only [List.append_assoc, List.singleton_append]

theorem powerRun_cancel_merge_suffix (l r tail : List (I × ℤ)) (a h : I) (u v z : ℤ)
    (hl : (l ++ [(h, u)]).IsChain (fun x y => x.1 ≠ y.1))
    (hr : ((h, v) :: (r ++ tail)).IsChain (fun x y => x.1 ≠ y.1))
    (hnl : ∀ x ∈ l, x.2 ≠ 0) (hnr : ∀ x ∈ r ++ tail, x.2 ≠ 0) (huv : u + v ≠ 0) :
    ∃ q : List (I × ℤ),
      (q ++ tail).IsChain (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ q ++ tail, x.2 ≠ 0) ∧
      powerRunEval (q ++ tail) = powerRunEval (l ++ [(h, u), (a, -z)]) *
        powerRunEval ((a, z) :: (h, v) :: (r ++ tail)) := by
  refine ⟨l ++ (h, u + v) :: r, ?_⟩
  simp only [List.append_assoc, List.cons_append]
  refine ⟨powerRun_merge_chain l (r ++ tail) h u v hl hr, ?_,
    (powerRun_cancel_merge_boundary l (r ++ tail) a h u v z).symm⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hnl x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact huv
    · exact hnr x hx

theorem negative_positive_increment_suffix (l r tail : List (I × ℤ)) (a h : I)
    (u v : ℤ) (hne : u ≠ v)
    (hl : (l ++ [(h, -u), (a, -1)]).IsChain (fun x y => x.1 ≠ y.1))
    (hr : ((a, 1) :: (h, v) :: (r ++ tail)).IsChain (fun x y => x.1 ≠ y.1))
    (hnl : ∀ x ∈ l ++ [(h, -u), (a, -1)], x.2 ≠ 0)
    (hnr : ∀ x ∈ (a, 1) :: (h, v) :: (r ++ tail), x.2 ≠ 0) :
    ∃ q : List (I × ℤ),
      (q ++ tail).IsChain (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ q ++ tail, x.2 ≠ 0) ∧
      powerRunEval (q ++ tail) = powerRunEval (l ++ [(h, -u), (a, -1)]) *
        powerRunEval ((a, 1) :: (h, v) :: (r ++ tail)) := by
  have hl' : ((l ++ [(h, -u)]) ++ [(a, -1)]).IsChain
      (fun x y : I × ℤ => x.1 ≠ y.1) := by
    simpa only [List.append_assoc, List.singleton_append] using hl
  apply powerRun_cancel_merge_suffix l r tail a h (-u) v 1 hl'.left_of_append hr.tail
  · intro x hx
    exact hnl x (List.mem_append_left _ hx)
  · intro x hx
    exact hnr x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  · omega

theorem suffixBlocks_acc_ne_one {B : Type*} (block tail : B → List (I × ℤ))
    (R : B → B → Prop) (hnt : ∀ b, tail b ≠ [])
    (hstep : ∀ i j, R i j → ∀ acc : List (I × ℤ),
      (acc ++ tail i).IsChain (fun x y => x.1 ≠ y.1) →
      (∀ x ∈ acc ++ tail i, x.2 ≠ 0) →
      ∃ q : List (I × ℤ), (q ++ tail j).IsChain (fun x y => x.1 ≠ y.1) ∧
        (∀ x ∈ q ++ tail j, x.2 ≠ 0) ∧
        powerRunEval (q ++ tail j) = powerRunEval (acc ++ tail i) * powerRunEval (block j))
    (rest : List B) (prev : B) (acc : List (I × ℤ))
    (hrest : (prev :: rest).IsChain R)
    (ha : (acc ++ tail prev).IsChain (fun x y => x.1 ≠ y.1))
    (han : ∀ x ∈ acc ++ tail prev, x.2 ≠ 0) :
    powerRunEval (acc ++ tail prev) * (rest.map (fun b => powerRunEval (block b))).prod ≠ 1 := by
  induction rest generalizing prev acc with
  | nil =>
    have hn : acc ++ tail prev ≠ [] := fun h => hnt prev (List.append_eq_nil_iff.mp h).2
    simpa using powerRunEval_ne_one (acc ++ tail prev) hn han ha
  | cons b rest ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hrest
    obtain ⟨q, hq, hqn, hqe⟩ := hstep prev b hab acc ha han
    have h := ih b q htail hq hqn
    simpa only [List.map_cons, List.prod_cons, hqe, mul_assoc] using h
end FreeComplements
