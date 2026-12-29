import FreeComplements.Group.DisjointIncrements
import CStarAbsorption.TriangularGenerators
import Mathlib.Order.Fin.Basic

namespace FreeComplements
variable {G : Type*} [Group G]

def intervalPrefix (f : ℕ → G) (k : ℕ) : G :=
  ((List.range' 1 k).map f).prod

theorem intervalPrefix_mul_interval (f : ℕ → G) {l r : ℕ} (hlr : l ≤ r) :
    intervalPrefix f l * ((List.range' (l + 1) (r - l)).map f).prod =
      intervalPrefix f r := by
  unfold intervalPrefix
  rw [← List.prod_append, ← List.map_append]
  have he := List.range'_append (s := 1) (m := l) (n := r - l) (step := 1)
  simpa [Nat.add_comm, Nat.add_sub_of_le hlr] using congrArg
    (fun xs : List ℕ => (xs.map f).prod) he

theorem intervalPrefix_difference (f : ℕ → G) {l r : ℕ} (hlr : l ≤ r) :
    (intervalPrefix f l)⁻¹ * intervalPrefix f r =
      ((List.range' (l + 1) (r - l)).map f).prod := by
  rw [← intervalPrefix_mul_interval f hlr]
  simp


def previousEndpoint {n : ℕ} (j : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cases 0 (fun i => j i.castSucc)

theorem previousEndpoint_add_two_le {n : ℕ} (j : Fin (n + 1) → ℕ)
    (hfirst : 2 ≤ j 0) (hgap : ∀ i : Fin n, j i.castSucc + 2 ≤ j i.succ)
    (i : Fin (n + 1)) : previousEndpoint j i + 2 ≤ j i := by
  cases i using Fin.cases with
  | zero => exact hfirst
  | succ i => exact hgap i

theorem endpoint_le_previousEndpoint {n : ℕ} (j : Fin (n + 1) → ℕ)
    (hmono : StrictMono j) {i k : Fin (n + 1)} (hik : i < k) :
    j i ≤ previousEndpoint j k := by
  cases k using Fin.cases with
  | zero => exact False.elim (not_lt_of_ge (Fin.zero_le i) hik)
  | succ k =>
    exact hmono.monotone (show i ≤ k.castSucc from by
      change i.val ≤ k.val
      change i.val < k.val + 1 at hik
      omega)

theorem prefixIntervals_pairwise_disjoint {n : ℕ} (j : Fin (n + 1) → ℕ)
    (hmono : StrictMono j) :
    Pairwise (fun i k => Disjoint (Set.Icc (previousEndpoint j i + 1) (j i))
      (Set.Icc (previousEndpoint j k + 1) (j k))) := by
  intro i k hne
  apply Set.disjoint_left.mpr
  intro x hxi hxk
  rcases lt_or_gt_of_ne hne with hik | hki
  · have h := endpoint_le_previousEndpoint j hmono hik
    have := hxi.2
    have := hxk.1
    omega
  · have h := endpoint_le_previousEndpoint j hmono hki
    have := hxk.2
    have := hxi.1
    omega


theorem spacedPrefixes_lift_injective {n : ℕ}
    (a h : G) (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (N : ℕ) (q : ℕ → ℤ) (hq : StrictMonoOn q (Set.Icc 1 N))
    (hqpos : ∀ k ∈ Set.Icc 1 N, 0 < q k) (j : Fin (n + 1) → ℕ)
    (hfirst : 2 ≤ j 0) (hgap : ∀ i : Fin n, j i.castSucc + 2 ≤ j i.succ)
    (hbound : ∀ i, j i ≤ N) :
    Function.Injective (FreeGroup.lift (fun i => intervalPrefix (fun k => a * h ^ q k)
      (j i))) := by
  have hmono : StrictMono j := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    have := hgap i
    omega)
  have htwo := previousEndpoint_add_two_le j hfirst hgap
  have hd := disjointIncrements_lift_injective a h hpair N q hq hqpos
    (fun i => previousEndpoint j i + 1) j (fun i => ⟨Nat.succ_le_succ (Nat.zero_le _), hbound i⟩)
    (fun i => by
      change previousEndpoint j i + 1 < j i
      have := htwo i
      omega) (prefixIntervals_pairwise_disjoint j hmono)
  apply (CStarAbsorption.finConsecutiveDifference_lift_injective_iff _).mp
  have he : CStarAbsorption.finConsecutiveDifference
      (fun i => intervalPrefix (fun k => a * h ^ q k) (j i)) =
      (fun i => ((List.range' (previousEndpoint j i + 1)
        (j i + 1 - (previousEndpoint j i + 1))).map (fun k => a * h ^ q k)).prod) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [CStarAbsorption.finConsecutiveDifference, previousEndpoint, intervalPrefix]
    | succ i =>
      rw [CStarAbsorption.finConsecutiveDifference_succ]
      have hij : j i.castSucc ≤ j i.succ := by have := hgap i; omega
      rw [intervalPrefix_difference _ hij]
      simp [previousEndpoint]
  rw [he]
  exact hd


/-- P02, including the vacuous empty family. Spacing implies strict ordering. -/
theorem spacedPrefixes_lift_injective_fin {d : ℕ}
    (a h : G) (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (N : ℕ) (q : ℕ → ℤ) (hq : StrictMonoOn q (Set.Icc 1 N))
    (hqpos : ∀ k ∈ Set.Icc 1 N, 0 < q k) (j : Fin d → ℕ)
    (hfirst : ∀ i, i.val = 0 → 2 ≤ j i)
    (hgap : ∀ i k, i.val + 1 = k.val → j i + 2 ≤ j k)
    (hbound : ∀ i, j i ≤ N) :
    Function.Injective (FreeGroup.lift (fun i => intervalPrefix (fun k => a * h ^ q k)
      (j i))) := by
  cases d with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n =>
    exact spacedPrefixes_lift_injective a h hpair N q hq hqpos j (hfirst 0 rfl)
      (fun i => hgap i.castSucc i.succ rfl) hbound
end FreeComplements
