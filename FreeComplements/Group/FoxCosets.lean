import FreeComplements.Group.FoxGeometry
import FreeComplements.Group.AxisGeodesic
namespace FreeComplements
variable {I : Type*} [DecidableEq I]

/-- The explicit cyclic-word axis has distinct integer-coordinate vertices. -/
theorem cyclicAxisVertex_injective (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hp : 0 < L.length) :
    Function.Injective (cyclicAxisVertex L) := by
  have hw : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hL.isReduced.reduce_eq]
  have hn : FreeGroup.mk L ≠ 1 := by
    intro he
    have hh := congrArg FreeGroup.toWord he
    rw [hw, FreeGroup.toWord_one] at hh
    simp [hh] at hp
  intro i j he
  apply conjugateAxisVertex_injective hn
  simpa only [conjugateAxisVertex, hw, reduceCyclically_eq_of_cyclicallyReduced L hL] using
    congrArg (fun v => cyclicConjugator (FreeGroup.mk L) * v) he
/-- Cyclic-word prefix translation is exactly translation of integer coordinates. -/
theorem cyclic_prefix_eq_zpow_mul_iff (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hp : 0 < L.length)
    (i j : ℕ) (hi : i ≤ L.length) (hj : j ≤ L.length) (m : ℤ) :
    FreeGroup.mk (L.take i) = FreeGroup.mk L ^ m * FreeGroup.mk (L.take j) ↔
      (i : ℤ) = (j : ℤ) + (L.length : ℤ) * m := by
  have he : cyclicAxisVertex L (i : ℤ) = FreeGroup.mk (L.take i) := by
    simpa only [mul_zero, add_zero, cyclicBlockVertex, zpow_zero, one_mul] using
      cyclicAxisVertex_block_le L hp 0 i hi
  have hf := cyclicAxisVertex_block_le L hp m j hj
  change cyclicAxisVertex L ((j : ℤ) + (L.length : ℤ) * m) =
    FreeGroup.mk L ^ m * FreeGroup.mk (L.take j) at hf
  rw [← he, ← hf, (cyclicAxisVertex_injective L hL hp).eq_iff]
omit [DecidableEq I] in
/-- Same-generator Fox endpoints cannot occupy both boundary vertices of a cyclically reduced word. -/
theorem foxEndpointIndex_not_opposite_ends (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (i j : Fin L.length)
    (hgen : L[i.val].1 = L[j.val].1)
    (hi : (foxEndpointIndex L i).val = 0)
    (hj : (foxEndpointIndex L j).val = L.length) : False := by
  have hi0 : i.val = 0 := by
    dsimp [foxEndpointIndex] at hi
    split at hi <;> omega
  have hjlast : j.val + 1 = L.length := by
    dsimp [foxEndpointIndex] at hj
    split at hj <;> omega
  have hit : L[i.val].2 = true := by
    cases h : L[i.val].2
    · simp only [foxEndpointIndex, h, Bool.false_eq_true, ↓reduceIte] at hi
      omega
    · rfl
  have hjf : L[j.val].2 = false := by
    cases h : L[j.val].2
    · rfl
    · simp only [foxEndpointIndex, h, ↓reduceIte] at hj
      omega
  have hhead : L[i.val] ∈ L.head? := by
    rw [List.head?_eq_getElem?, ← hi0, List.getElem?_eq_getElem i.isLt]
    rfl
  have hlast : L[j.val] ∈ L.getLast? := by
    have hjidx : L.length - 1 = j.val := by omega
    rw [List.getLast?_eq_getElem?, hjidx, List.getElem?_eq_getElem j.isLt]
    rfl
  have hh := hL.2 _ hlast _ hhead hgen.symm
  simp only [hit, hjf, Bool.false_eq_true] at hh
omit [DecidableEq I] in
/-- Blueprint G06: distinct same-generator Fox endpoints are distinct modulo the cyclic subgroup. -/
theorem foxEndpoint_mul_inv_not_mem_zpowers (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (i j : Fin L.length)
    (hgen : L[i.val].1 = L[j.val].1) (hne : i ≠ j) :
    foxEndpoint L i * (foxEndpoint L j)⁻¹ ∉ Subgroup.zpowers (FreeGroup.mk L) := by
  classical
  intro hm
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hm
  have he : foxEndpoint L i = FreeGroup.mk L ^ m * foxEndpoint L j := by
    rw [hm]
    simp only [inv_mul_cancel_right]
  have hp : 0 < L.length := by omega
  have hc := (cyclic_prefix_eq_zpow_mul_iff L hL hp
    (foxEndpointIndex L i).val (foxEndpointIndex L j).val
    (Nat.le_of_lt_succ (foxEndpointIndex L i).isLt)
    (Nat.le_of_lt_succ (foxEndpointIndex L j).isLt) m).mp he
  have hi : ((foxEndpointIndex L i).val : ℤ) ≤ L.length := by
    exact_mod_cast Nat.le_of_lt_succ (foxEndpointIndex L i).isLt
  have hj : ((foxEndpointIndex L j).val : ℤ) ≤ L.length := by
    exact_mod_cast Nat.le_of_lt_succ (foxEndpointIndex L j).isLt
  have hmlo : -1 ≤ m := by
    by_contra hh
    have hm2 : m ≤ -2 := by omega
    nlinarith [Int.natCast_nonneg (foxEndpointIndex L i).val]
  have hmhi : m ≤ 1 := by
    by_contra hh
    have hm2 : 2 ≤ m := by omega
    nlinarith [Int.natCast_nonneg (foxEndpointIndex L j).val]
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with hm1 | hm0 | hm1
  · simp only [hm1, mul_neg_one] at hc
    exact foxEndpointIndex_not_opposite_ends L hL i j hgen (by omega) (by omega)
  · simp only [hm0, mul_zero, add_zero] at hc
    exact hne ((foxEndpointIndex_eq_iff L hL.isReduced i j hgen).mp (Fin.ext (by omega)))
  · simp only [hm1, mul_one] at hc
    exact foxEndpointIndex_not_opposite_ends L hL j i hgen.symm (by omega) (by omega)
end FreeComplements
