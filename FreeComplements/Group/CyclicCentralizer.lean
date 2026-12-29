import FreeComplements.Group.AxisPreservation
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace FreeComplements

theorem integer_isometry_translation (f : ℤ → ℤ) (ell : ℤ) (hp : 0 < ell)
    (hd : ∀ i j, (f j - f i).natAbs = (j - i).natAbs)
    (hs : f ell = f 0 + ell) (i : ℤ) : f i = i + f 0 := by
  have h₀ := hd 0 i
  have h₁ := hd ell i
  rw [hs] at h₁
  omega

variable {I : Type*} [DecidableEq I]

theorem conjugateAxisProjection_vertex {g : FreeGroup I} (hg : g ≠ 1) (i : ℤ) :
    conjugateAxisProjection g (conjugateAxisVertex g i) = i := by
  symm
  apply (conjugateAxisProjection_eq_iff hg (conjugateAxisVertex g i) i).mpr
  intro j
  simp only [SimpleGraph.dist_self, Nat.zero_le]

theorem conjugateAxis_commute_vertex {g h : FreeGroup I} (hg : g ≠ 1)
    (hcomm : Commute h g) (i : ℤ) :
    conjugateAxisVertex g (conjugateAxisProjection g (h * conjugateAxisVertex g i)) =
      h * conjugateAxisVertex g i := by
  obtain ⟨j, hj⟩ := (conjugateAxis_mem_mul_iff hg hcomm (conjugateAxisVertex g i)).mpr ⟨i, rfl⟩
  rw [← hj, conjugateAxisProjection_vertex hg]

theorem conjugateAxis_commute_coord_dist {g h : FreeGroup I} (hg : g ≠ 1)
    (hcomm : Commute h g) (i j : ℤ) :
    (conjugateAxisProjection g (h * conjugateAxisVertex g j) -
      conjugateAxisProjection g (h * conjugateAxisVertex g i)).natAbs = (j - i).natAbs := by
  rw [← conjugateAxisVertex_dist hg, conjugateAxis_commute_vertex hg hcomm,
    conjugateAxis_commute_vertex hg hcomm, freeCayleyGraph_dist_left,
    conjugateAxisVertex_dist hg]

theorem conjugateAxis_commute_coord_shift {g h : FreeGroup I} (hg : g ≠ 1)
    (hcomm : Commute h g) (i : ℤ) :
    conjugateAxisProjection g
      (h * conjugateAxisVertex g (i + (FreeGroup.reduceCyclically g.toWord).length)) =
    conjugateAxisProjection g (h * conjugateAxisVertex g i) +
      (FreeGroup.reduceCyclically g.toWord).length := by
  rw [conjugateAxisVertex_translate hg, ← mul_assoc, hcomm.eq, mul_assoc,
    conjugateAxisProjection_translate hg]

theorem conjugateAxis_commute_coord {g h : FreeGroup I} (hg : g ≠ 1)
    (hcomm : Commute h g) (i : ℤ) :
    conjugateAxisProjection g (h * conjugateAxisVertex g i) =
      i + conjugateAxisProjection g (h * conjugateAxisVertex g 0) := by
  apply integer_isometry_translation
    (fun j => conjugateAxisProjection g (h * conjugateAxisVertex g j))
    (FreeGroup.reduceCyclically g.toWord).length _ (conjugateAxis_commute_coord_dist hg hcomm) _ i
  · exact_mod_cast cyclicCore_length_pos hg
  · simpa only [zero_add] using conjugateAxis_commute_coord_shift hg hcomm 0

theorem conjugateAxis_commute_translate {g h : FreeGroup I} (hg : g ≠ 1)
    (hcomm : Commute h g) (i : ℤ) : h * conjugateAxisVertex g i =
      conjugateAxisVertex g (i + conjugateAxisProjection g (h * conjugateAxisVertex g 0)) := by
  rw [← conjugateAxis_commute_coord hg hcomm i, conjugateAxis_commute_vertex hg hcomm]

noncomputable def centralizerTranslation (g : FreeGroup I) (hg : g ≠ 1) :
    Subgroup.centralizer ({g} : Set (FreeGroup I)) →* Multiplicative ℤ where
  toFun h := Multiplicative.ofAdd
    (conjugateAxisProjection g ((h : FreeGroup I) * conjugateAxisVertex g 0))
  map_one' := by
    change conjugateAxisProjection g (1 * conjugateAxisVertex g 0) = 0
    simp only [one_mul, conjugateAxisProjection_vertex hg]
  map_mul' := by
    intro h k
    change conjugateAxisProjection g (((h : FreeGroup I) * (k : FreeGroup I)) *
      conjugateAxisVertex g 0) =
      conjugateAxisProjection g ((h : FreeGroup I) * conjugateAxisVertex g 0) +
      conjugateAxisProjection g ((k : FreeGroup I) * conjugateAxisVertex g 0)
    have hh : Commute (h : FreeGroup I) g := Subgroup.mem_centralizer_singleton_iff.mp h.property
    have hk : Commute (k : FreeGroup I) g := Subgroup.mem_centralizer_singleton_iff.mp k.property
    rw [mul_assoc, ← conjugateAxis_commute_vertex hg hk 0, conjugateAxis_commute_coord hg hh]
    rw [conjugateAxisProjection_vertex hg, add_comm]

theorem centralizerTranslation_injective (g : FreeGroup I) (hg : g ≠ 1) :
    Function.Injective (centralizerTranslation g hg) := by
  intro h k he
  change conjugateAxisProjection g ((h : FreeGroup I) * conjugateAxisVertex g 0) =
    conjugateAxisProjection g ((k : FreeGroup I) * conjugateAxisVertex g 0) at he
  have hv := congrArg (conjugateAxisVertex g) he
  rw [conjugateAxis_commute_vertex hg (Subgroup.mem_centralizer_singleton_iff.mp h.property),
    conjugateAxis_commute_vertex hg (Subgroup.mem_centralizer_singleton_iff.mp k.property)] at hv
  exact Subtype.ext (mul_right_cancel hv)

omit [DecidableEq I] in
theorem freeGroup_centralizer_isCyclic {g : FreeGroup I} (hg : g ≠ 1) :
    IsCyclic (Subgroup.centralizer ({g} : Set (FreeGroup I))) := by
  classical
  exact isCyclic_of_injective (centralizerTranslation g hg) (centralizerTranslation_injective g hg)

omit [DecidableEq I] in
theorem freeGroup_exists_centralizer_root {g : FreeGroup I} (hg : g ≠ 1) :
    ∃ r : FreeGroup I, ∃ n : ℕ, 0 < n ∧ g = r ^ n ∧
      Subgroup.zpowers r = Subgroup.centralizer ({g} : Set (FreeGroup I)) := by
  obtain ⟨r, hr⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top
    (Subgroup.centralizer ({g} : Set (FreeGroup I)))).mp (freeGroup_centralizer_isCyclic hg)
  have hm : g ∈ Subgroup.zpowers r := by
    rw [hr, Subgroup.mem_centralizer_singleton_iff]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hn : n ≠ 0 := fun h0 =>
      hg (by simpa only [h0, Nat.cast_zero, zpow_zero] using hk.symm)
    exact ⟨r, n, Nat.pos_of_ne_zero hn, by simpa only [zpow_natCast] using hk.symm, hr⟩
  · have hn : n ≠ 0 := fun h0 =>
      hg (by simpa only [h0, Nat.cast_zero, neg_zero, zpow_zero] using hk.symm)
    refine ⟨r⁻¹, n, Nat.pos_of_ne_zero hn, ?_, ?_⟩
    · simpa only [zpow_neg, zpow_natCast, inv_pow] using hk.symm
    · simpa only [Subgroup.zpowers_inv] using hr

omit [DecidableEq I] in
theorem freeGroup_rootFree_centralizer {g : FreeGroup I} (hg : RootFree g) :
    Subgroup.centralizer ({g} : Set (FreeGroup I)) = Subgroup.zpowers g := by
  obtain ⟨r, n, hn, he, hr⟩ := freeGroup_exists_centralizer_root hg.1
  have hn₁ : n = 1 := by
    by_contra hne
    exact hg.2 ⟨r, n, by omega, he⟩
  have hgr : g = r := by simpa only [hn₁, pow_one] using he
  exact hr.symm.trans (congrArg Subgroup.zpowers hgr.symm)

omit [DecidableEq I] in
theorem freeGroup_centralizer_generator_rootFree {g r : FreeGroup I} (hg : g ≠ 1)
    (n : ℕ) (he : g = r ^ n)
    (hr : Subgroup.zpowers r = Subgroup.centralizer ({g} : Set (FreeGroup I))) :
    RootFree r := by
  have hr₁ : r ≠ 1 := fun h => hg (by simpa only [h, one_pow] using he)
  refine ⟨hr₁, ?_⟩
  rintro ⟨s, m, hm, hsm⟩
  have hs : Commute s g := by
    rw [he, hsm, ← pow_mul]
    exact Commute.self_pow s (m * n)
  have hsr : s ∈ Subgroup.zpowers r := by
    rw [hr, Subgroup.mem_centralizer_singleton_iff]
    exact hs.eq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hsr
  have hz : r ^ ((k : ℤ) * (m : ℤ)) = r ^ (1 : ℤ) := by
    rw [zpow_mul, zpow_natCast, hk, zpow_one, ← hsm]
  have heq : k * (m : ℤ) = 1 :=
    (injective_zpow_iff_not_isOfFinOrder.mpr (freeGroup_infiniteOrder hr₁)) hz
  by_cases hk₀ : k ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg hk₀ (Int.natCast_nonneg m)
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg m)
    omega

omit [DecidableEq I] in
theorem freeGroup_exists_maximal_root {g : FreeGroup I} (hg : g ≠ 1) :
    ∃ r : FreeGroup I, ∃ n : ℕ, 0 < n ∧ RootFree r ∧ g = r ^ n ∧
      Subgroup.centralizer ({g} : Set (FreeGroup I)) = Subgroup.zpowers r := by
  obtain ⟨r, n, hn, he, hr⟩ := freeGroup_exists_centralizer_root hg
  exact ⟨r, n, hn, freeGroup_centralizer_generator_rootFree hg n he hr, he, hr.symm⟩

end FreeComplements
