import FreeComplements.Group.FoxGeometry
import Mathlib.Algebra.BigOperators.Fin

namespace FreeComplements
variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem foxEndpoint_cons_succ (a : I × Bool) (L : List (I × Bool)) (i : Fin L.length) :
    foxEndpoint (a :: L) i.succ = FreeGroup.mk [a] * foxEndpoint L i := by
  simp only [foxEndpoint, foxEndpointIndex, Fin.val_succ, List.getElem_cons_succ]
  cases h : L[i.val].2 <;> simp [FreeGroup.mul_mk]

noncomputable def foxLetterTerm (j : I) (L : List (I × Bool)) (i : Fin L.length) :
    MonoidAlgebra ℤ (FreeGroup I) :=
  if L[i.val].1 = j then
    if L[i.val].2 then MonoidAlgebra.of ℤ (FreeGroup I) (foxEndpoint L i)
    else -MonoidAlgebra.of ℤ (FreeGroup I) (foxEndpoint L i)
  else 0

theorem foxLetterTerm_cons_succ (j : I) (a : I × Bool) (L : List (I × Bool))
    (i : Fin L.length) :
    foxLetterTerm j (a :: L) i.succ =
      MonoidAlgebra.of ℤ (FreeGroup I) (FreeGroup.mk [a]) * foxLetterTerm j L i := by
  simp only [foxLetterTerm, Fin.val_succ, List.getElem_cons_succ, foxEndpoint_cons_succ,
    map_mul]
  split
  · split <;> simp_all
  · simp

theorem foxLetterTerm_cons_zero (j : I) (a : I × Bool) (L : List (I × Bool)) :
    foxLetterTerm j (a :: L) 0 = foxDerivative j (FreeGroup.mk [a]) := by
  rcases a with ⟨i, b⟩
  cases b
  all_goals simp only [foxLetterTerm, foxEndpoint, foxEndpointIndex, Fin.val_zero,
    List.getElem_cons_zero]
  all_goals simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.take_zero,
    List.take_succ_cons, ← FreeGroup.one_eq_mk, map_one]
  · change (if i = j then -MonoidAlgebra.of ℤ (FreeGroup I) (FreeGroup.of i)⁻¹ else 0) =
      foxDerivative j (FreeGroup.of i)⁻¹
    rw [foxDerivative_inv, foxDerivative_of]
    split <;> simp_all
  · exact (foxDerivative_of j i).symm

theorem foxDerivative_eq_sum_letters (j : I) (L : List (I × Bool)) :
    foxDerivative j (FreeGroup.mk L) = ∑ i : Fin L.length, foxLetterTerm j L i := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk, foxDerivative_one]
  | cons a L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    rw [foxLetterTerm_cons_zero]
    simp_rw [foxLetterTerm_cons_succ]
    rw [← Finset.mul_sum, ← ih]
    change foxDerivative j (FreeGroup.mk ([a] ++ L)) = _
    rw [← FreeGroup.mul_mk, foxDerivative_mul]

theorem foxLetterTerm_apply (j : I) (L : List (I × Bool)) (i : Fin L.length)
    (x : FreeGroup I) :
    foxLetterTerm j L i x =
      if L[i.val].1 = j then
        if foxEndpoint L i = x then (if L[i.val].2 then 1 else -1) else 0
      else 0 := by
  unfold foxLetterTerm
  split
  · split <;> simp_all [MonoidAlgebra.of, MonoidAlgebra.single_apply, apply_ite]
  · rfl

theorem foxDerivative_coeff_endpoint (L : List (I × Bool)) (hL : FreeGroup.IsReduced L)
    (i : Fin L.length) :
    foxDerivative L[i.val].1 (FreeGroup.mk L) (foxEndpoint L i) =
      if L[i.val].2 then 1 else -1 := by
  rw [foxDerivative_eq_sum_letters]
  change (MonoidAlgebra.coeff (∑ k : Fin L.length, foxLetterTerm L[i.val].1 L k))
    (foxEndpoint L i) = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  change (∑ k : Fin L.length, foxLetterTerm L[i.val].1 L k (foxEndpoint L i)) = _
  rw [Finset.sum_eq_single i]
  · simp [foxLetterTerm_apply]
  · intro b _ hb
    by_cases hg : L[b.val].1 = L[i.val].1
    · have he : foxEndpoint L b ≠ foxEndpoint L i :=
        fun h => hb ((foxEndpoint_eq_iff L hL b i hg).mp h)
      simp [foxLetterTerm_apply, hg, he]
    · simp [foxLetterTerm_apply, hg]
  · simp

theorem foxDerivative_ne_zero_at_occurrence (L : List (I × Bool))
    (hL : FreeGroup.IsReduced L) (i : Fin L.length) :
    foxDerivative L[i.val].1 (FreeGroup.mk L) ≠ 0 := by
  intro hz
  have hc := foxDerivative_coeff_endpoint L hL i
  rw [hz] at hc
  change (0 : ℤ) = (if L[i.val].2 then 1 else -1) at hc
  cases h : L[i.val].2 <;> simp [h] at hc

theorem foxDerivative_ne_zero_of_mem (L : List (I × Bool)) (hL : FreeGroup.IsReduced L)
    (j : I) (b : Bool) (hmem : (j, b) ∈ L) : foxDerivative j (FreeGroup.mk L) ≠ 0 := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have hn := foxDerivative_ne_zero_at_occurrence L hL ⟨i, hi⟩
  simpa only [he] using hn

theorem foxDerivative_ne_zero_of_toWord_mem (g : FreeGroup I) (j : I) (b : Bool)
    (hmem : (j, b) ∈ g.toWord) : foxDerivative j g ≠ 0 := by
  simpa only [FreeGroup.mk_toWord] using
    foxDerivative_ne_zero_of_mem g.toWord FreeGroup.isReduced_toWord j b hmem

end FreeComplements
