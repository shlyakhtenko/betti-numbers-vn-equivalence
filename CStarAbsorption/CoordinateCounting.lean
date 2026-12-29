import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Losing one free coordinate in an exceptional selection -/
namespace CStarAbsorption
variable {α : Type*} [Fintype α] {p : ℕ}

/-- A coordinate determined by all the others removes one factor from the count. -/
theorem card_le_pow_of_coordinate_determined (s : Finset (Fin (p + 1) → α))
    (i : Fin (p + 1))
    (h : ∀ x ∈ s, ∀ y ∈ s, (∀ k : Fin p, x (i.succAbove k) = y (i.succAbove k)) →
      x i = y i) : s.card ≤ Fintype.card α ^ p := by
  let f : s → (Fin p → α) := fun x k => x.1 (i.succAbove k)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · exact h x.1 x.2 y.1 y.2 (fun k => congrFun he k)
    · exact congrFun he k
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

theorem card_fixed_coordinate_le (m : ℕ) (i : Fin (p + 1)) (c : ℕ) :
    (Finset.univ.filter (fun x : Fin (p + 1) → Fin m => (x i).val = c)).card ≤ m ^ p := by
  have h := card_le_pow_of_coordinate_determined
    (Finset.univ.filter (fun x : Fin (p + 1) → Fin m => (x i).val = c)) i
  simp only [Fintype.card_fin] at h
  apply h
  intro x hx y hy _
  apply Fin.ext
  exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

theorem card_offset_coordinate_le (m : ℕ) (i j : Fin (p + 1)) (hij : i ≠ j) (d : ℕ) :
    (Finset.univ.filter (fun x : Fin (p + 1) → Fin m =>
      (x i).val = (x j).val + d)).card ≤ m ^ p := by
  have h := card_le_pow_of_coordinate_determined
    (Finset.univ.filter (fun x : Fin (p + 1) → Fin m => (x i).val = (x j).val + d)) i
  simp only [Fintype.card_fin] at h
  apply h
  intro x hx y hy he
  have hj : x j = y j := by
    rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, rfl⟩
    · exact False.elim (hij hji.symm)
    · exact he k
  apply Fin.ext
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  rw [hx', hy', hj]

theorem card_filter_exists_le {I X : Type*} [Fintype I] [Fintype X]
    (R : I → X → Prop) [DecidableRel R] (B : ℕ)
    (h : ∀ i, (Finset.univ.filter (R i)).card ≤ B) :
    (Finset.univ.filter (fun x => ∃ i, R i x)).card ≤ Fintype.card I * B := by
  classical
  have he : Finset.univ.filter (fun x => ∃ i, R i x) =
      Finset.univ.biUnion (fun i => Finset.univ.filter (R i)) := by
    ext x
    simp
  rw [he]
  calc
    _ ≤ ∑ i : I, (Finset.univ.filter (R i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

abbrev BadIndexWitness (k : ℕ) := (Fin k × Fin 2) ⊕ (Fin k × Fin k × Fin 2)

def badIndexEvent {k m : ℕ} (e : BadIndexWitness k) (x : Fin k → Fin m) : Prop :=
  match e with
  | .inl (i,c) => (x i).val = c.val
  | .inr (i,j,d) => i ≠ j ∧ (x i).val = (x j).val + d.val

noncomputable abbrev badIndexEventDecidable {k m : ℕ} :
    DecidableRel (badIndexEvent (k := k) (m := m)) := fun _ _ => Classical.propDecidable _
attribute [local instance] badIndexEventDecidable

theorem card_badIndexEvent_le (m : ℕ) (e : BadIndexWitness (p + 1)) :
    (Finset.univ.filter (badIndexEvent (m := m) e)).card ≤ m ^ p := by
  classical
  rcases e with ⟨i,c⟩ | ⟨i,j,d⟩
  · simpa only [badIndexEvent] using card_fixed_coordinate_le m i c.val
  · by_cases hij : i = j
    · simp [badIndexEvent, hij]
    · simpa only [badIndexEvent, ne_eq, hij, not_false_eq_true, true_and] using card_offset_coordinate_le m i j hij d.val

theorem card_badIndexTuples_le (m : ℕ) :
    (Finset.univ.filter (fun x : Fin (p + 1) → Fin m =>
      ∃ e : BadIndexWitness (p + 1), badIndexEvent e x)).card ≤
      (2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p := by
  have h := card_filter_exists_le (badIndexEvent (m := m)) (m ^ p) (card_badIndexEvent_le m)
  simpa only [BadIndexWitness, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

theorem no_badIndexEvent_iff {k m : ℕ} (x : Fin k → Fin m) :
    (¬ ∃ e : BadIndexWitness k, badIndexEvent e x) ↔
      (∀ i, 2 ≤ (x i).val) ∧
      (∀ i j, i ≠ j → (x i).val + 2 ≤ (x j).val ∨ (x j).val + 2 ≤ (x i).val) := by
  constructor
  · intro h
    constructor
    · intro i
      by_contra hi
      have hc : (x i).val < 2 := by omega
      exact h ⟨.inl (i, ⟨(x i).val, hc⟩), rfl⟩
    · intro i j hij
      by_contra hsep
      have he : (x i).val = (x j).val ∨ (x i).val = (x j).val + 1 ∨
          (x j).val = (x i).val + 1 := by omega
      rcases he with he | he | he
      · exact h ⟨.inr (i,j,0), hij, by simpa using he⟩
      · exact h ⟨.inr (i,j,1), hij, he⟩
      · exact h ⟨.inr (j,i,1), Ne.symm hij, he⟩
  · rintro ⟨hsmall, hsep⟩ ⟨e, he⟩
    rcases e with ⟨i,c⟩ | ⟨i,j,d⟩
    · change (x i).val = c.val at he
      have hi := hsmall i
      have hc := c.isLt
      omega
    · obtain ⟨hij, he⟩ := he
      have hs := hsep i j hij
      have hd := d.isLt
      omega

theorem card_badPrefixTuples_le (m : ℕ) :
    (Finset.univ.filter (fun x : Fin (p + 1) → Fin m × Bool =>
      ∃ e : BadIndexWitness (p + 1), badIndexEvent e (fun i => (x i).1))).card ≤
      ((2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p) * 2 ^ (p + 1) := by
  classical
  let s := Finset.univ.filter (fun x : Fin (p + 1) → Fin m × Bool =>
    ∃ e : BadIndexWitness (p + 1), badIndexEvent e (fun i => (x i).1))
  let t := Finset.univ.filter (fun x : Fin (p + 1) → Fin m =>
    ∃ e : BadIndexWitness (p + 1), badIndexEvent e x)
  let f : s → t × (Fin (p + 1) → Bool) := fun x =>
    (⟨fun i => (x.1 i).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩, fun i => (x.1 i).2)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    apply Prod.ext
    · exact congrFun (congrArg (fun z => z.1.val) he) i
    · exact congrFun (congrArg Prod.snd he) i
  have hcard := Fintype.card_le_of_injective f hf
  have hb : t.card ≤ (2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p :=
    card_badIndexTuples_le m
  have hst : s.card ≤ t.card * 2 ^ (p + 1) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] using hcard
  exact hst.trans (Nat.mul_le_mul_right _ hb)

end CStarAbsorption
