import FreeComplements.Group.IncrementLists
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.List.Range

namespace FreeComplements

theorem intervalRange_split {l r : ℕ} (hlr : l < r) :
    List.range' l (r + 1 - l) = l :: (List.range' (l + 1) (r - l - 1) ++ [r]) := by
  rw [show r + 1 - l = (r - l) + 1 by omega, List.range'_succ]
  apply congrArg (List.cons l)
  symm
  calc
    List.range' (l + 1) (r - l - 1) ++ [r] =
        List.range' (l + 1) (r - l - 1) ++ List.range' ((l + 1) + (r - l - 1)) 1 := by
      rw [List.range'_one]
      congr 2
      omega
    _ = List.range' (l + 1) ((r - l - 1) + 1) := by
      simpa only [Nat.one_mul] using
        (List.range'_append (s := l + 1) (m := r - l - 1) (n := 1) (step := 1))
    _ = List.range' (l + 1) (r - l) := by congr 1; omega

theorem disjointIntervals_left_injective {B : Type*} (left right : B → ℕ)
    (hlr : ∀ i, left i ≤ right i)
    (hdis : Pairwise (fun i j => Disjoint (Set.Icc (left i) (right i))
      (Set.Icc (left j) (right j)))) : Function.Injective left := by
  intro i j he
  by_contra hne
  have hi : left i ∈ Set.Icc (left i) (right i) := ⟨le_rfl, hlr i⟩
  have hj : left i ∈ Set.Icc (left j) (right j) := by rw [he]; exact ⟨le_rfl, hlr j⟩
  exact (hdis hne).notMem_of_mem_left hi hj

theorem disjointIntervals_right_injective {B : Type*} (left right : B → ℕ)
    (hlr : ∀ i, left i ≤ right i)
    (hdis : Pairwise (fun i j => Disjoint (Set.Icc (left i) (right i))
      (Set.Icc (left j) (right j)))) : Function.Injective right := by
  intro i j he
  by_contra hne
  have hi : right i ∈ Set.Icc (left i) (right i) := ⟨hlr i, le_rfl⟩
  have hj : right i ∈ Set.Icc (left j) (right j) := by rw [he]; exact ⟨hlr j, le_rfl⟩
  exact (hdis hne).notMem_of_mem_left hi hj


/-- The exact disjoint-interval increment freeness statement of P01. -/
theorem disjointIncrements_lift_injective {G B : Type*} [Group G]
    (a h : G) (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (N : ℕ) (q : ℕ → ℤ) (hq : StrictMonoOn q (Set.Icc 1 N))
    (hqpos : ∀ k ∈ Set.Icc 1 N, 0 < q k) (left right : B → ℕ)
    (hbounds : ∀ i, 1 ≤ left i ∧ right i ≤ N) (hlr : ∀ i, left i < right i)
    (hdis : Pairwise (fun i j => Disjoint (Set.Icc (left i) (right i))
      (Set.Icc (left j) (right j)))) :
    Function.Injective (FreeGroup.lift (fun i =>
      ((List.range' (left i) (right i + 1 - left i)).map (fun k => a * h ^ q k)).prod)) := by
  have hleft := disjointIntervals_left_injective left right (fun i => (hlr i).le) hdis
  have hright := disjointIntervals_right_injective left right (fun i => (hlr i).le) hdis
  have hfirst : Function.Injective (fun i => q (left i)) := by
    intro i j he
    exact hleft (hq.injOn ⟨(hbounds i).1, (hlr i).le.trans (hbounds i).2⟩
      ⟨(hbounds j).1, (hlr j).le.trans (hbounds j).2⟩ he)
  have hlast : Function.Injective (fun i => q (right i)) := by
    intro i j he
    exact hright (hq.injOn ⟨(hbounds i).1.trans (hlr i).le, (hbounds i).2⟩
      ⟨(hbounds j).1.trans (hlr j).le, (hbounds j).2⟩ he)
  have heList (i : B) : (List.range' (left i) (right i + 1 - left i)).map q =
      q (left i) :: ((List.range' (left i + 1) (right i - left i - 1)).map q ++
        [q (right i)]) := by
    rw [intervalRange_split (hlr i)]
    simp
  have hn (i : B) (k : ℤ) (hk : k ∈ q (left i) ::
      ((List.range' (left i + 1) (right i - left i - 1)).map q ++ [q (right i)])) :
      k ≠ 0 := by
    rw [← heList i] at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have hj' := List.mem_range'_1.mp hj
    have hb := hbounds i
    have hl := hlr i
    exact ne_of_gt (hqpos j ⟨by omega, by omega⟩)
  have hi := incrementLists_lift_injective_of_free_pair a h hpair
    (fun i => q (left i)) (fun i => q (right i))
    (fun i => (List.range' (left i + 1) (right i - left i - 1)).map q) hfirst hlast hn
  simpa only [← heList, List.map_map, Function.comp_def] using hi
end FreeComplements
