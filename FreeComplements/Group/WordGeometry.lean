import FreeComplements.Group.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.OrderOfElement

namespace FreeComplements
variable {I : Type*} [DecidableEq I]

noncomputable def cyclicCore (g : FreeGroup I) : FreeGroup I :=
  FreeGroup.mk (FreeGroup.reduceCyclically g.toWord)

noncomputable def cyclicConjugator (g : FreeGroup I) : FreeGroup I :=
  FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)

theorem cyclicCore_isCyclicallyReduced (g : FreeGroup I) :
    FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically g.toWord) :=
  FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord

theorem cyclicConjugator_core (g : FreeGroup I) :
    cyclicConjugator g * cyclicCore g * (cyclicConjugator g)⁻¹ = g := by
  simp only [cyclicConjugator, cyclicCore, FreeGroup.inv_mk, FreeGroup.mul_mk]
  rw [FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically,
    FreeGroup.mk_toWord]

theorem cyclicCore_ne_one_iff (g : FreeGroup I) : cyclicCore g ≠ 1 ↔ g ≠ 1 := by
  have he : (MulAut.conj (cyclicConjugator g)) (cyclicCore g) = g :=
    cyclicConjugator_core g
  simpa only [he] using
    (not_congr (map_eq_one_iff (MulAut.conj (cyclicConjugator g))
      (MulAut.conj (cyclicConjugator g)).injective (x := cyclicCore g))).symm

theorem cyclicCore_properPower_iff (g : FreeGroup I) : ProperPower (cyclicCore g) ↔ ProperPower g := by
  have he : (MulAut.conj (cyclicConjugator g)) (cyclicCore g) = g :=
    cyclicConjugator_core g
  simpa only [he] using
    (properPower_equiv_iff (MulAut.conj (cyclicConjugator g)) (cyclicCore g)).symm

theorem cyclicCore_rootFree_iff (g : FreeGroup I) : RootFree (cyclicCore g) ↔ RootFree g := by
  simp only [RootFree, cyclicCore_ne_one_iff, cyclicCore_properPower_iff]

omit [DecidableEq I] in
theorem freeGroup_infiniteOrder {g : FreeGroup I} (hg : g ≠ 1) : ¬ IsOfFinOrder g :=
  not_isOfFinOrder_of_isMulTorsionFree hg

theorem cyclicallyReduced_toWord_pow (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (n : ℕ) :
    (FreeGroup.mk L ^ n).toWord = (List.replicate n L).flatten := by
  rw [FreeGroup.pow_mk, FreeGroup.toWord_mk, (hL.flatten_replicate n).isReduced.reduce_eq]

theorem cyclicallyReduced_norm_pow (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (n : ℕ) :
    FreeGroup.norm (FreeGroup.mk L ^ n) = n * L.length := by
  rw [FreeGroup.norm, cyclicallyReduced_toWord_pow L hL n]
  simp

theorem cyclicCore_toWord (g : FreeGroup I) :
    (cyclicCore g).toWord = FreeGroup.reduceCyclically g.toWord := by
  rw [cyclicCore, FreeGroup.toWord_mk, (cyclicCore_isCyclicallyReduced g).isReduced.reduce_eq]

theorem exists_cyclicallyReduced_conjugate (g : FreeGroup I) :
    ∃ t c : FreeGroup I, FreeGroup.IsCyclicallyReduced c.toWord ∧ g = t * c * t⁻¹ ∧
      (c ≠ 1 ↔ g ≠ 1) ∧ (ProperPower c ↔ ProperPower g) := by
  refine ⟨cyclicConjugator g, cyclicCore g, ?_, (cyclicConjugator_core g).symm,
    cyclicCore_ne_one_iff g, cyclicCore_properPower_iff g⟩
  rw [cyclicCore_toWord]
  exact cyclicCore_isCyclicallyReduced g

end FreeComplements
