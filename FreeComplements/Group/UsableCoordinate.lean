import FreeComplements.Operator.FoxCoordinateInjectivity
import FreeComplements.Group.FoxCoefficients
import FreeComplements.Group.CyclicCentralizer
import FreeComplements.Group.FreePair

/-!
# Selecting a usable Fox coordinate and a free pair

The coordinate-selection part of blueprint C03. The later positive-prefix
amplifying word and its cocycle identity are separate obligations.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {I : Type*} [DecidableEq I]

theorem foxDerivative_zpow_eq_zero {i : I} {g : FreeGroup I}
    (hg : foxDerivative i g = 0) (m : ℤ) : foxDerivative i (g ^ m) = 0 := by
  cases m with
  | ofNat n => simp [foxDerivative_pow, hg]
  | negSucc n => simp [zpow_negSucc, foxDerivative_inv, foxDerivative_pow, hg]

theorem foxDerivative_zero_of_mem_generator_zpowers {i j : I} (hij : i ≠ j)
    {g : FreeGroup I} (hg : g ∈ Subgroup.zpowers (FreeGroup.of j)) :
    foxDerivative i g = 0 := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact foxDerivative_zpow_eq_zero (by simp [foxDerivative_of, hij.symm]) m

theorem exists_nonzero_foxDerivative {g : FreeGroup I} (hg : g ≠ 1) :
    ∃ i : I, foxDerivative i g ≠ 0 := by
  have hw : g.toWord ≠ [] := fun h => hg (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨⟨i, b⟩, hm⟩ := List.exists_mem_of_ne_nil _ hw
  exact ⟨i, foxDerivative_ne_zero_of_toWord_mem g i b hm⟩

omit [DecidableEq I] in
theorem freeGroup_generator_rootFree (j : I) : RootFree (FreeGroup.of j) := by
  refine ⟨FreeGroup.of_ne_one j, ?_⟩
  rintro ⟨h, m, hm, he⟩
  let φ : FreeGroup I →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have hd := congrArg (fun x => Multiplicative.toAdd (φ x)) he
  simp only [map_pow, toAdd_pow] at hd
  have hφ : Multiplicative.toAdd (φ (FreeGroup.of j)) = 1 := by simp [φ]
  rw [hφ, nsmul_eq_mul] at hd
  have hmdiv : (m : ℤ) ∣ (1 : ℤ) := ⟨Multiplicative.toAdd (φ h), hd⟩
  have hm1 : m = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hmdiv)
  omega

theorem exists_usable_fox_coordinate [Nontrivial I] {g : FreeGroup I} (hg : g ≠ 1) :
    ∃ j : I, g ∉ Subgroup.zpowers (FreeGroup.of j) ∧
      (∃ i : I, i ≠ j ∧ foxDerivative i g ≠ 0) := by
  obtain ⟨i, hi⟩ := exists_nonzero_foxDerivative hg
  obtain ⟨j, hji⟩ := exists_ne i
  refine ⟨j, ?_, ⟨i, hji.symm, hi⟩⟩
  intro hm
  exact hi (foxDerivative_zero_of_mem_generator_zpowers hji.symm hm)

omit [DecidableEq I] in
theorem generator_not_commute_of_not_mem_zpowers (j : I) {g : FreeGroup I}
    (hg : g ∉ Subgroup.zpowers (FreeGroup.of j)) : ¬ Commute (FreeGroup.of j) g := by
  intro hc
  apply hg
  rw [← freeGroup_rootFree_centralizer (freeGroup_generator_rootFree j)]
  exact Subgroup.mem_centralizer_singleton_iff.mpr hc.symm

theorem exists_usable_free_pair [Nontrivial I] {g : FreeGroup I} (hg : g ≠ 1) :
    ∃ j : I, g ∉ Subgroup.zpowers (FreeGroup.of j) ∧
      (∃ i : I, i ≠ j ∧ foxDerivative i g ≠ 0) ∧
      ¬ Commute (FreeGroup.of j) g ∧
      Function.Injective (FreeGroup.lift (fun b : Bool => cond b (FreeGroup.of j) g)) := by
  obtain ⟨j, hj, hi⟩ := exists_usable_fox_coordinate hg
  have hc := generator_not_commute_of_not_mem_zpowers j hj
  exact ⟨j, hj, hi, hc, freeGroup_pair_lift_injective hc⟩

omit [DecidableEq I] in
theorem exists_rootFree_kernel_coordinate {n : ℕ} (hn : 2 ≤ n)
    {g : FreeGroup (Fin n)} (hg : RootFree g) :
    ∃ j : Fin n, g ∉ Subgroup.zpowers (FreeGroup.of j) ∧
      (∃ i : Fin n, i ≠ j ∧ foxDerivative i g ≠ 0) ∧
      ¬ Commute (FreeGroup.of j) g ∧
      Function.Injective (FreeGroup.lift (fun b : Bool => cond b (FreeGroup.of j) g)) ∧
      Function.Injective
        (projectionCompression (foxKernelProjection hg) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) j).comp
        (foxKernelProjection hg)) := by
  letI hnontrivial : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj, hi, hc, hfree⟩ := exists_usable_free_pair hg.1
  have hP := foxKernelCoordinate_full hg j hi
  exact ⟨j, hj, hi, hc, hfree, hP.2.2.1, hP.2.2.2⟩

end FreeComplements
