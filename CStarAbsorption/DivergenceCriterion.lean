import CStarAbsorption.WordLeibniz
import CStarAbsorption.CyclicWordSegments

/-! # Zero divergence from free-factor derivative data -/
namespace CStarAbsorption

variable {I A : Type*} [Ring A] [Algebra ℂ A]

theorem wordDerivation_trace_factorWord (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (φ : A →ₗ[ℂ] ℂ) (hφ : ∀ a b, φ (a * b) = φ (b * a)) (w : List (I × A)) :
    φ (D (factorWordValue w)) = ((wordCuts w).map
      (fun t => φ (D t.2.1.2 * factorWordValue (t.2.2 ++ t.1)))).sum := by
  simpa only [factorWordValue, wordCuts_map, List.map_map, Function.comp_def, List.map_append]
    using wordDerivation_trace_prod D hD φ hφ (w.map Prod.snd)

theorem wordDerivation_trace_factorWord_zero (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (φ : A →ₗ[ℂ] ℂ) (hφ : ∀ a b, φ (a * b) = φ (b * a)) (w : List (I × A))
    (hcut : ∀ p a q, w = p ++ a :: q → φ (D a.2 * factorWordValue (q ++ p)) = 0) :
    φ (D (factorWordValue w)) = 0 := by
  rw [wordDerivation_trace_factorWord D hD φ hφ w]
  exact List.sum_eq_zero (fun z hz => Exists.elim (List.mem_map.mp hz) (fun t ht =>
    ht.2 ▸ hcut t.1 t.2.1 t.2.2 ((mem_wordCuts w t.1 t.2.1 t.2.2).mp ht.1)))

/-- Finite linear combinations of insertions of a centered opposite-factor element. -/
noncomputable def factorInsertionSpan (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (i : Bool) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ u s v, u ∈ S i ∧ v ∈ S i ∧ s ∈ S (!i) ∧ φ s = 0 ∧ x = u * s * v}

theorem factorInsertionSpan_trace_zero (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily S φ) (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) (i : Bool) {x : A}
    (hx : x ∈ factorInsertionSpan S φ i) : φ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, s, v, hu, hv, hs, hcs, rfl⟩ := hx
    exact free_centered_sandwich S φ hf hφ htr (by cases i <;> decide) hu hs hv hcs
  | zero => exact map_zero φ
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy, add_zero]
  | smul c x hx ih => simp only [map_smul, ih, smul_zero]

theorem free_cyclic_cut_insertionSpan (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily S φ) (hφ : φ 1 = 1)
    (p q : List (Bool × A)) (a : Bool × A)
    (hv : FactorWordValid S (p ++ a :: q)) (hz : ∀ t ∈ p ++ a :: q, φ t.2 = 0)
    (hc : FactorWordCyclic (p ++ a :: q)) (hlen : 4 ≤ (p ++ a :: q).length)
    {x : A} (hx : x ∈ factorInsertionSpan S φ a.1) :
    φ (x * factorWordValue (q ++ p)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, s, v, hu, hv', hs, hcs, rfl⟩ := hx
    exact free_cyclic_cut_insertion S φ hf hφ p q a hv hz hc hlen u s v hu hv' hs hcs
  | zero => simp only [zero_mul, map_zero]
  | add x y hx hy ihx ihy => simp only [add_mul, map_add, ihx, ihy, add_zero]
  | smul c x hx ih => simp only [smul_mul_assoc, map_smul, ih, smul_zero]

/-- Algebraic divergence criterion. Its insertion and two-letter hypotheses must be
verified for the particular derivation before applying it. -/
theorem freeDerivation_zero_divergence (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily S φ) (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a * b) = φ (b * a)) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (hins : ∀ i a, a ∈ S i → D a ∈ factorInsertionSpan S φ i)
    (htwo : ∀ i a b, a ∈ S i → b ∈ S (!i) → φ a = 0 → φ b = 0 → φ (D (a * b)) = 0)
    {x : A} (hx : x ∈ Algebra.adjoin ℂ {a | ∃ i, a ∈ S i}) : φ (D x) = 0 := by
  apply cyclicFunctional_zero_adjoin S φ (φ.comp D) hφ ?_ ?_ ?_ ?_ hx
  · intro a b
    change φ (D (a * b)) = φ (D (b * a))
    rw [hD, hD, map_add, map_add, htr a (D b), htr (D a) b, add_comm]
  · simp only [LinearMap.comp_apply, wordDerivation_one D hD, map_zero]
  · intro i a ha
    exact factorInsertionSpan_trace_zero S φ hf hφ htr i (hins i a ha)
  · intro w hv hz hlen hc
    change φ (D (factorWordValue w)) = 0
    rcases bool_cyclic_length_two_or_four w hc hlen with htwoLen | hlong
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp htwoLen
      have hab := List.isChain_pair.mp (factorWordCyclic_isChain hc)
      have hbidx : b.1 = !a.1 := by
        cases ha : a.1 <;> cases hb : b.1 <;> simp_all
      have hb : b.2 ∈ S (!a.1) := by simpa only [hbidx] using hv b (by simp)
      simpa only [factorWordValue, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one] using
        htwo a.1 a.2 b.2 (hv a (by simp)) hb (hz a (by simp)) (hz b (by simp))
    · apply wordDerivation_trace_factorWord_zero D hD φ htr w
      intro p a q he
      subst w
      exact free_cyclic_cut_insertionSpan S φ hf hφ p q a hv hz hc hlong
        (hins a.1 a.2 (hv a (by simp)))

end CStarAbsorption
