import FreeComplements.Group.UsableCoordinate

/-! # Exact positive amplifying words and the C03 cocycle identity -/

namespace FreeComplements
open Complementation
variable {G : Type*} [Group G]

/-- The positive exponent increments of P03, indexed starting at one. -/
def amplifyingExponent (m j : ℕ) : ℕ := (m + 2) ^ j - (m + 2) ^ (j - 1)

/-- P03's positive prefixes in their source multiplication order. -/
def amplifyingPrefix (a h : G) (m : ℕ) : ℕ → G
  | 0 => 1
  | j + 1 => amplifyingPrefix a h m j * (a * h ^ amplifyingExponent m (j + 1))

def amplifyingWord (a h : G) (m : ℕ) : G := amplifyingPrefix a h m m * a

theorem regularCocycle_pow_eq_zero {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) {h : G} (hh : c h = 0) (q : ℕ) : c (h ^ q) = 0 := by
  simp [regularCocycle_pow hc, hh]

theorem amplifyingPrefix_cocycle {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) (a h : G) (hh : c h = 0) (m j : ℕ) :
    c (amplifyingPrefix a h m j) =
      ∑ l ∈ Finset.range j, leftRegular (amplifyingPrefix a h m l) (c a) := by
  induction j with
  | zero => simp [amplifyingPrefix, regularCocycle_one hc]
  | succ j ih =>
    rw [amplifyingPrefix, hc, hc, regularCocycle_pow_eq_zero hc hh, map_zero, add_zero,
      ih, Finset.sum_range_succ]

theorem amplifyingWord_cocycle {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) (a h : G) (hh : c h = 0) (m : ℕ) :
    c (amplifyingWord a h m) =
      ∑ l ∈ Finset.range (m + 1), leftRegular (amplifyingPrefix a h m l) (c a) := by
  rw [amplifyingWord, hc, amplifyingPrefix_cocycle hc a h hh, Finset.sum_range_succ]

theorem amplifyingPrefix_map {H : Type*} [Group H] (φ : G →* H)
    (a h : G) (m j : ℕ) :
    φ (amplifyingPrefix a h m j) = amplifyingPrefix (φ a) (φ h) m j := by
  induction j with
  | zero => simp [amplifyingPrefix]
  | succ j ih => simp [amplifyingPrefix, ih]

theorem amplifyingPrefix_degree (a h : G) (φ : G →* Multiplicative ℤ)
    (ha : φ a = Multiplicative.ofAdd 1) (hh : φ h = 1) (m j : ℕ) :
    Multiplicative.toAdd (φ (amplifyingPrefix a h m j)) = j := by
  induction j with
  | zero => simp [amplifyingPrefix]
  | succ j ih => simp [amplifyingPrefix, ha, hh, ih]

theorem amplifyingWord_ne_one_of_degree (a h : G) (φ : G →* Multiplicative ℤ)
    (ha : φ a = Multiplicative.ofAdd 1) (hh : φ h = 1) (m : ℕ) :
    amplifyingWord a h m ≠ 1 := by
  intro he
  have hd := congrArg (fun x => Multiplicative.toAdd (φ x)) he
  simp [amplifyingWord, ha, amplifyingPrefix_degree a h φ ha hh] at hd
  omega

theorem amplifyingWord_ne_one_of_free_pair (a h : G)
    (hf : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (m : ℕ) :
    amplifyingWord a h m ≠ 1 := by
  let φ := FreeGroup.lift (fun b : Bool => cond b a h)
  let d : FreeGroup Bool →* Multiplicative ℤ :=
    FreeGroup.lift (fun b => if b then Multiplicative.ofAdd 1 else 1)
  have hn := amplifyingWord_ne_one_of_degree (FreeGroup.of true) (FreeGroup.of false) d
    (by simp [d]) (by simp [d]) m
  intro he
  apply hn
  apply hf
  simpa [amplifyingWord, amplifyingPrefix_map, φ] using he

noncomputable def amplifyingOperator (a h : G) (m : ℕ) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  ∑ l ∈ Finset.range (m + 1), leftRegularOperator (amplifyingPrefix a h m l)

theorem amplifyingOperator_apply (a h : G) (m : ℕ) (v : GroupHilbert G) :
    amplifyingOperator a h m v =
      ∑ l ∈ Finset.range (m + 1), leftRegular (amplifyingPrefix a h m l) v := by
  simp [amplifyingOperator, ContinuousLinearMap.sum_apply, leftRegularOperator]

noncomputable def foxAmplifyingRow {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ) :
    PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) →L[ℂ]
      GroupHilbert (FreeGroup (Fin n)) :=
  (amplifyingOperator (FreeGroup.of j) g m).comp
    ((PiLp.proj 2 _ j).comp (foxKernelProjection hg))

theorem foxKernelProjection_fixes_range {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) {k : PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n)))}
    (hk : k ∈ Set.range (foxKernelProjection hg)) : foxKernelProjection hg k = k := by
  obtain ⟨v, rfl⟩ := hk
  exact DFunLike.congr_fun (foxKernelProjection_properties hg).2.1 v

theorem foxKernel_cocycle_vanishes {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) {k : PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n)))}
    (hk : k ∈ Set.range (foxKernelProjection hg)) : regularCocycle (fun i => k i) g = 0 := by
  rw [← foxRow_apply]
  exact (Set.ext_iff.mp (foxKernelProjection_properties hg).2.2.2.1 k).mp hk

theorem foxAmplifyingRow_cocycle {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (j : Fin n) (m : ℕ)
    {k : PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n)))}
    (hk : k ∈ Set.range (foxKernelProjection hg)) :
    regularCocycle (fun i => k i) (amplifyingWord (FreeGroup.of j) g m) =
      foxAmplifyingRow hg j m k := by
  rw [amplifyingWord_cocycle (regularCocycle_isCocycle _) _ _
    (foxKernel_cocycle_vanishes hg hk), regularCocycle_of]
  simp [foxAmplifyingRow, foxKernelProjection_fixes_range hg hk, amplifyingOperator_apply]

theorem regularCocycle_zpow_eq_zero {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) {h : G} (hh : c h = 0) (q : ℤ) : c (h ^ q) = 0 := by
  cases q with
  | ofNat q => simpa using regularCocycle_pow_eq_zero hc hh q
  | negSucc q => simp [zpow_negSucc, regularCocycle_inv hc,
      regularCocycle_pow_eq_zero hc hh]

theorem exists_rootFree_amplifying_coordinate {n : ℕ} (hn : 2 ≤ n)
    {g : FreeGroup (Fin n)} (hg : RootFree g) :
    ∃ j : Fin n, g ∉ Subgroup.zpowers (FreeGroup.of j) ∧
      (∃ i : Fin n, i ≠ j ∧ foxDerivative i g ≠ 0) ∧
      ¬ Commute (FreeGroup.of j) g ∧
      Function.Injective (FreeGroup.lift (fun b : Bool => cond b (FreeGroup.of j) g)) ∧
      Function.Injective
        (projectionCompression (foxKernelProjection hg) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) j).comp
        (foxKernelProjection hg)) ∧
      ∀ m : ℕ, amplifyingWord (FreeGroup.of j) g m ≠ 1 ∧
        ∀ k : PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))),
          k ∈ Set.range (foxKernelProjection hg) →
          regularCocycle (fun i => k i) (amplifyingWord (FreeGroup.of j) g m) =
            foxAmplifyingRow hg j m k := by
  obtain ⟨j, hj, hi, hc, hf, hP, hd⟩ := exists_rootFree_kernel_coordinate hn hg
  exact ⟨j, hj, hi, hc, hf, hP, hd, fun m =>
    ⟨amplifyingWord_ne_one_of_free_pair _ _ hf m,
      fun _ hk => foxAmplifyingRow_cocycle hg j m hk⟩⟩

theorem amplifyingExponent_intCast (m j : ℕ) :
    (amplifyingExponent m j : ℤ) = (m + 2 : ℤ) ^ j - (m + 2 : ℤ) ^ (j - 1) := by
  simp [amplifyingExponent, Nat.cast_sub
    (pow_le_pow_right' (by omega : 1 ≤ m + 2) (Nat.sub_le j 1))]

end FreeComplements
