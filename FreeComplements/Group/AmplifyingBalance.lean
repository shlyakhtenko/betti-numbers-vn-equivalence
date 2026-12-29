import FreeComplements.Group.AmplifyingWord
import CStarAbsorption.PrefixDegreeBalance
import CStarAbsorption.SignedWordDegree
import CStarAbsorption.TrimmedPrefixes

namespace FreeComplements
open CStarAbsorption
variable {G : Type*} [Group G]

theorem amplifyingPrefix_weight (w : Bool → ℤ) (m j : ℕ) :
    freeWordWeight w (amplifyingPrefix (FreeGroup.of true) (FreeGroup.of false) m j) =
      (j : ℤ) * w true + ((m + 2 : ℤ) ^ j - 1) * w false := by
  induction j with
  | zero => simp [amplifyingPrefix, freeWordWeight_one]
  | succ j ih =>
    rw [amplifyingPrefix, freeWordWeight_mul, ih, freeWordWeight_mul,
      freeWordWeight_of, freeWordWeight_pow, freeWordWeight_of, amplifyingExponent_intCast]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring


theorem amplifyingPrefix_short_relation_degrees_zero {n : ℕ} (m : ℕ)
    (l : List (Fin (n + 1) × Bool)) (hzero : ∀ x ∈ l, x.1 ≠ 0)
    (hlen : l.length < m + 2)
    (hrel : signedWordEval (fun i : Fin (n + 1) =>
      amplifyingPrefix (FreeGroup.of true) (FreeGroup.of false) m i.val) l = 1) :
    ∀ i, signedDegree l i = 0 := by
  have ht0 := signedDegree_eq_zero_of_absent l 0 hzero
  have hsize : (∑ i : Fin (n + 1), |signedDegree l i|) < (m + 2 : ℤ) :=
    (signedDegree_total_le_length l).trans_lt (by exact_mod_cast hlen)
  have he := signedWordEval_weight (fun b : Bool => if b then 0 else 1)
    (fun i : Fin (n + 1) =>
      amplifyingPrefix (FreeGroup.of true) (FreeGroup.of false) m i.val) l
  rw [hrel, freeWordWeight_one] at he
  simp only [amplifyingPrefix_weight, Bool.false_eq_true,
    ite_true, ite_false, mul_zero, mul_one, zero_add] at he
  have hb := prefix_degree_balance_fin (m + 2 : ℤ) (by omega) n
    (fun i => signedDegree l i) (fun _ => 0) ht0
    (by simpa using hsize) (by simpa using he.symm) (by simpa using he.symm)
  exact hb.1


theorem map_signedWordEval {H I : Type*} [Group H] (F : G →* H) (z : I → G)
    (l : List (I × Bool)) : F (signedWordEval z l) = signedWordEval (fun i => F (z i)) l := by
  induction l with
  | nil => exact F.map_one
  | cons x l ih =>
    cases x with
    | mk i b => cases b <;> simp [signedWordEval, ih]

theorem amplifyingPrefix_short_relation_degrees {n : ℕ} (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (m : ℕ)
    (l : List (Fin n × Bool)) (hlen : l.length < m + 2)
    (hrel : signedWordEval (fun i : Fin n => amplifyingPrefix a h m (i.val + 1)) l = 1) :
    ∀ i, signedDegree l i = 0 := by
  let F := FreeGroup.lift (fun b : Bool => cond b a h)
  have hr : signedWordEval (fun i : Fin n =>
      amplifyingPrefix (FreeGroup.of true) (FreeGroup.of false) m (i.val + 1)) l = 1 := by
    apply hpair
    simpa [map_signedWordEval, amplifyingPrefix_map, F] using hrel
  let l' := l.map (fun x => (x.1.succ, x.2))
  have hz : ∀ x ∈ l', x.1 ≠ 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Fin.succ_ne_zero _
  have hl : l'.length < m + 2 := by simpa [l'] using hlen
  have hr' : signedWordEval (fun i : Fin (n + 1) =>
      amplifyingPrefix (FreeGroup.of true) (FreeGroup.of false) m i.val) l' = 1 := by
    rw [signedWordEval_relabel]
    exact hr
  have hb := amplifyingPrefix_short_relation_degrees_zero m l' hz hl hr'
  intro i
  rw [← signedDegree_relabel_injective Fin.succ (Fin.succ_injective n) l i]
  exact hb i.succ


open Filter in
theorem amplifyingPrefix_eventual_balance (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (p : ℕ) (s : Bool) :
    ∀ᶠ m in atTop, ∀ x : Fin (2 * p) → Fin m,
      signedWordEval (fun i : Fin m => amplifyingPrefix a h m (i.val + 1))
        (alternatingWord s (List.ofFn x)) = 1 →
      ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0 := by
  filter_upwards [eventually_ge_atTop (2 * p)] with m hm
  intro x hx
  apply amplifyingPrefix_short_relation_degrees a h hpair m _ _ hx
  simpa only [alternatingWord_length, List.length_ofFn] using
    (show 2 * p < m + 2 by omega)
end FreeComplements
