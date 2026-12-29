import FreeComplements.Group.CayleyTree

namespace FreeComplements
variable {I : Type*} [DecidableEq I]

theorem cayleyPath_word (u v : FreeGroup I) (p : freeCayleyGraph.Walk u v) (hp : p.IsPath) :
    cayleyWalkWord p = (u⁻¹ * v).toWord := by
  have hm : FreeGroup.mk (cayleyWalkWord p) = u⁻¹ * v :=
    (eq_inv_mul_iff_mul_eq).mpr (cayleyWalkWord_endpoint p)
  have ht := congrArg FreeGroup.toWord hm
  simpa only [FreeGroup.toWord_mk, (cayleyWalkWord_reduced_of_isPath p hp).reduce_eq] using ht

theorem freeCayleyGraph_dist (u v : FreeGroup I) :
    freeCayleyGraph.dist u v = FreeGroup.norm (u⁻¹ * v) := by
  obtain ⟨p, hp⟩ := freeCayleyGraph_connected.exists_walk_length_eq_dist u v
  have hpath := p.isPath_of_length_eq_dist hp
  rw [FreeGroup.norm, ← cayleyPath_word u v p hpath, cayleyWalkWord_length, hp]

theorem freeCayleyGraph_dist_left (g u v : FreeGroup I) :
    freeCayleyGraph.dist (g * u) (g * v) = freeCayleyGraph.dist u v := by
  simp [freeCayleyGraph_dist, mul_assoc]

theorem cyclicallyReduced_norm_zpow (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (n : ℤ) :
    FreeGroup.norm (FreeGroup.mk L ^ n) = n.natAbs * L.length := by
  cases n with
  | ofNat n => simpa using cyclicallyReduced_norm_pow L hL n
  | negSucc n => simpa only [zpow_negSucc, FreeGroup.norm_inv_eq, Int.natAbs_negSucc] using cyclicallyReduced_norm_pow L hL (n + 1)

theorem cyclicallyReduced_dist_zpow (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (m n : ℤ) :
    freeCayleyGraph.dist (FreeGroup.mk L ^ m) (FreeGroup.mk L ^ n) =
      (n - m).natAbs * L.length := by
  rw [freeCayleyGraph_dist, ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg,
    cyclicallyReduced_norm_zpow L hL]

theorem zpow_mul_cyclicConjugator (g : FreeGroup I) (n : ℤ) :
    g ^ n * cyclicConjugator g = cyclicConjugator g * cyclicCore g ^ n := by
  have he := map_zpow (MulAut.conj (cyclicConjugator g)) (cyclicCore g) n
  change cyclicConjugator g * cyclicCore g ^ n * (cyclicConjugator g)⁻¹ =
    (cyclicConjugator g * cyclicCore g * (cyclicConjugator g)⁻¹) ^ n at he
  rw [cyclicConjugator_core] at he
  rw [← he]
  simp [mul_assoc]

theorem cyclicConjugator_orbit_dist (g : FreeGroup I) (m n : ℤ) :
    freeCayleyGraph.dist (g ^ m * cyclicConjugator g) (g ^ n * cyclicConjugator g) =
      (n - m).natAbs * (FreeGroup.reduceCyclically g.toWord).length := by
  rw [zpow_mul_cyclicConjugator, zpow_mul_cyclicConjugator, freeCayleyGraph_dist_left]
  exact cyclicallyReduced_dist_zpow _ (cyclicCore_isCyclicallyReduced g) m n

theorem cyclicCore_length_pos {g : FreeGroup I} (hg : g ≠ 1) :
    0 < (FreeGroup.reduceCyclically g.toWord).length := by
  by_contra hn
  have hz : FreeGroup.reduceCyclically g.toWord = [] :=
    by simpa using Nat.eq_zero_of_not_pos hn
  have hc := (cyclicCore_ne_one_iff g).mpr hg
  apply hc
  simp [cyclicCore, hz, ← FreeGroup.one_eq_mk]

theorem cyclicConjugator_orbit_injective {g : FreeGroup I} (hg : g ≠ 1) :
    Function.Injective (fun n : ℤ => g ^ n * cyclicConjugator g) := by
  intro m n he
  exact (injective_zpow_iff_not_isOfFinOrder.mpr (freeGroup_infiniteOrder hg))
    (mul_right_cancel he)

end FreeComplements
