import FreeComplements.Group.AmplifyingBalance
import CStarAbsorption.NonfreeSupportCounting
import FreeComplements.Group.SpacedPrefixes
import CStarAbsorption.CoordinateCounting
import CStarAbsorption.GoodPrefixTuples

namespace FreeComplements
open CStarAbsorption
variable {G : Type*} [Group G]

theorem amplifyingExponent_succ_factor (m j : ℕ) :
    (amplifyingExponent m (j + 1) : ℤ) = (m + 1 : ℤ) * (m + 2 : ℤ) ^ j := by
  rw [amplifyingExponent_intCast]
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

theorem amplifyingExponent_succ_pos (m j : ℕ) :
    0 < (amplifyingExponent m (j + 1) : ℤ) := by
  rw [amplifyingExponent_succ_factor]
  positivity

theorem amplifyingExponent_succ_strictMono (m : ℕ) :
    StrictMono (fun j => (amplifyingExponent m (j + 1) : ℤ)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [amplifyingExponent_succ_factor, amplifyingExponent_succ_factor, pow_succ]
  have hp : 0 < (m + 2 : ℤ) ^ j := by positivity
  exact mul_lt_mul_of_pos_left
    (lt_mul_of_one_lt_right hp (by omega)) (by positivity)

theorem amplifyingExponent_strictMonoOn (m N : ℕ) :
    StrictMonoOn (fun j => (amplifyingExponent m j : ℤ)) (Set.Icc 1 N) := by
  intro i hi j hj hij
  have hi1 := hi.1
  have hj1 := hj.1
  have he := amplifyingExponent_succ_strictMono m (show i - 1 < j - 1 by omega)
  simpa only [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] using he

theorem amplifyingPrefix_eq_intervalPrefix (a h : G) (m j : ℕ) :
    amplifyingPrefix a h m j =
      intervalPrefix (fun k => a * h ^ (amplifyingExponent m k : ℤ)) j := by
  induction j with
  | zero => simp [amplifyingPrefix, intervalPrefix]
  | succ j ih =>
    rw [amplifyingPrefix, ih]
    have he := intervalPrefix_mul_interval
      (fun k => a * h ^ (amplifyingExponent m k : ℤ)) (Nat.le_succ j)
    simpa using he


theorem amplifyingPrefix_spaced_lift_injective {d : ℕ} (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (m : ℕ) (j : Fin d → ℕ) (hfirst : ∀ i, i.val = 0 → 2 ≤ j i)
    (hgap : ∀ i k, i.val + 1 = k.val → j i + 2 ≤ j k) (hbound : ∀ i, j i ≤ m) :
    Function.Injective (FreeGroup.lift (fun i => amplifyingPrefix a h m (j i))) := by
  have hp (k : ℕ) (hk : k ∈ Set.Icc 1 m) : 0 < (amplifyingExponent m k : ℤ) := by
    have he := amplifyingExponent_succ_pos m (k - 1)
    simpa only [Nat.sub_add_cancel hk.1] using he
  simpa only [amplifyingPrefix_eq_intervalPrefix] using
    spacedPrefixes_lift_injective_fin a h hpair m (fun k => (amplifyingExponent m k : ℤ))
      (amplifyingExponent_strictMonoOn m m) hp j hfirst hgap hbound

theorem amplifyingPrefix_goodTuple_lift_injective {p : ℕ} (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (m : ℕ) (j : Fin (p + 1) → ℕ) (hsmall : ∀ i, 2 ≤ j i)
    (hsep : ∀ i k, i ≠ k → j i + 2 ≤ j k ∨ j k + 2 ≤ j i)
    (hbound : ∀ i, j i ≤ m) :
    Function.Injective (FreeGroup.lift (fun i => amplifyingPrefix a h m (j i))) := by
  let e := Tuple.sort j
  have hg (i : Fin p) : j (e i.castSucc) + 2 ≤ j (e i.succ) := by
    have hne : e i.castSucc ≠ e i.succ := by
      intro he
      exact (ne_of_lt (Fin.castSucc_lt_succ (i := i))) (e.injective he)
    have hs := hsep _ _ hne
    have hm := Tuple.monotone_sort j (Fin.castSucc_lt_succ (i := i)).le
    change j (e i.castSucc) ≤ j (e i.succ) at hm
    omega
  have hf := amplifyingPrefix_spaced_lift_injective a h hpair m (j ∘ e)
    (fun i _ => hsmall (e i)) (fun i k hik => by
      have hik' : i.val < p := by omega
      let i' : Fin p := ⟨i.val, hik'⟩
      have hei : i'.castSucc = i := by ext; rfl
      have hek : i'.succ = k := by ext; exact hik
      simpa only [Function.comp_def, hei, hek] using hg i')
    (fun i => hbound (e i))
  exact lift_injective_of_reindex _ e hf


theorem amplifyingPrefix_free_of_no_bad {p : ℕ} (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (m : ℕ) (x : Fin (p + 1) → Fin m)
    (hx : ¬ ∃ e : BadIndexWitness (p + 1), badIndexEvent e x) :
    Function.Injective (FreeGroup.lift (fun i =>
      amplifyingPrefix a h m ((x i).val + 1))) := by
  obtain ⟨hsmall, hsep⟩ := (no_badIndexEvent_iff x).mp hx
  apply amplifyingPrefix_goodTuple_lift_injective a h hpair m _
  · intro i
    have := hsmall i
    omega
  · intro i k hik
    have := hsep i k hik
    omega
  · intro i
    have := (x i).isLt
    omega

theorem card_nonfreeLabelTuples_amplifying_le (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (m p : ℕ) :
    (nonfreeLabelTuples (p + 1) (fun i : Fin m =>
      amplifyingPrefix a h m (i.val + 1))).card ≤
      (2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p := by
  classical
  apply le_trans (b := (Finset.univ.filter (fun x : Fin (p + 1) → Fin m =>
    ∃ e : BadIndexWitness (p + 1), badIndexEvent e x)).card)
  · apply Finset.card_le_card
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hbad
    exact (Finset.mem_filter.mp hx).2
      (amplifyingPrefix_free_of_no_bad a h hpair m x hbad)
  · exact card_badIndexTuples_le m

theorem card_maximalNonfree_amplifying_le (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (m p : ℕ) :
    (maximalNonfreeTuples (p + 1) (fun i : Fin m =>
      amplifyingPrefix a h m (i.val + 1))).card ≤
      ((2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p) * (p + 1) ^ (2 * (p + 1)) := by
  exact (card_maximalNonfreeTuples_le _ _).trans
    (Nat.mul_le_mul_right _ (card_nonfreeLabelTuples_amplifying_le a h hpair m p))

open Filter in
theorem normalized_maximalNonfree_amplifying_tendsto_zero (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (p : ℕ) :
    Tendsto (fun m : ℕ => ((maximalNonfreeTuples p (fun i : Fin m =>
      amplifyingPrefix a h m (i.val + 1))).card : ℝ) / (m : ℝ) ^ p)
      atTop (nhds 0) := by
  cases p with
  | zero => simp [maximalNonfreeTuples_zero]
  | succ p =>
    have hr : Tendsto (fun m : ℕ => (m : ℝ) ^ p / (m : ℝ) ^ (p + 1))
        atTop (nhds 0) :=
      (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (Nat.lt_succ_self p)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim := hr.mul_const
      (((2 * (p + 1) + 2 * (p + 1) ^ 2 : ℕ) : ℝ) * (p + 1 : ℝ) ^ (2 * (p + 1)))
    simp only [zero_mul] at hlim
    apply squeeze_zero (fun m => by positivity) _ hlim
    intro m
    have hc : ((maximalNonfreeTuples (p + 1) (fun i : Fin m =>
        amplifyingPrefix a h m (i.val + 1))).card : ℝ) ≤
        ((((2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p) *
          (p + 1) ^ (2 * (p + 1)) : ℕ) : ℝ) := by
      exact_mod_cast card_maximalNonfree_amplifying_le a h hpair m p
    have hd := div_le_div_of_nonneg_right hc
      (show (0 : ℝ) ≤ (m : ℝ) ^ (p + 1) by positivity)
    convert hd using 1
    push_cast
    ring
end FreeComplements
