import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Counting words with few distinct labels through label-pattern factorizations -/
namespace CStarAbsorption

theorem word_factors_through_support (N L q : ℕ) (x : Fin L → Fin N)
    (hq : (Finset.univ.image x).card = q) :
    ∃ labels : Fin q → Fin N, ∃ pattern : Fin L → Fin q, labels ∘ pattern = x := by
  classical
  let s := Finset.univ.image x
  have hc : Fintype.card s = q := by simpa only [Fintype.card_coe] using hq
  let e : s ≃ Fin q := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).val, fun i => e ⟨x i, ?_⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · funext i
    simp

noncomputable def factoredWords (N L q : ℕ) : Finset (Fin L → Fin N) := by
  classical
  exact Finset.univ.image (fun z : (Fin q → Fin N) × (Fin L → Fin q) => z.1 ∘ z.2)

theorem card_factoredWords_le (N L q : ℕ) :
    (factoredWords N L q).card ≤ N ^ q * q ^ L := by
  classical
  have h := Finset.card_image_le (s := Finset.univ)
    (f := fun z : (Fin q → Fin N) × (Fin L → Fin q) => z.1 ∘ z.2)
  simpa only [factoredWords, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] using h

theorem mem_factoredWords_of_support_card (N L q : ℕ) (x : Fin L → Fin N)
    (hq : (Finset.univ.image x).card = q) : x ∈ factoredWords N L q := by
  classical
  obtain ⟨labels, pattern, he⟩ := word_factors_through_support N L q x hq
  exact Finset.mem_image.mpr ⟨(labels,pattern), Finset.mem_univ _, he⟩

noncomputable def wordsWithSupportBelow (N L p : ℕ) : Finset (Fin L → Fin N) := by
  classical
  exact Finset.univ.filter (fun x => (Finset.univ.image x).card < p)

theorem card_wordsWithSupportBelow_le (N L p : ℕ) :
    (wordsWithSupportBelow N L p).card ≤ ∑ q ∈ Finset.range p, N ^ q * q ^ L := by
  classical
  have hs : wordsWithSupportBelow N L p ⊆
      (Finset.range p).biUnion (fun q => factoredWords N L q) := by
    intro x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨(Finset.univ.image x).card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · exact mem_factoredWords_of_support_card N L _ x rfl
  calc
    _ ≤ ((Finset.range p).biUnion (fun q => factoredWords N L q)).card := Finset.card_le_card hs
    _ ≤ ∑ q ∈ Finset.range p, (factoredWords N L q).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun q _ => card_factoredWords_le N L q)

open Filter in
theorem normalized_support_bound_tendsto_zero (L p : ℕ) :
    Tendsto (fun N : ℕ =>
      ∑ q ∈ Finset.range p, ((N : ℝ) ^ q / (N : ℝ) ^ p) * (q : ℝ) ^ L)
      atTop (nhds 0) := by
  have ht (q : ℕ) (hq : q ∈ Finset.range p) :
      Tendsto (fun N : ℕ => ((N : ℝ) ^ q / (N : ℝ) ^ p) * (q : ℝ) ^ L)
        atTop (nhds 0) := by
    have h := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (Finset.mem_range.mp hq)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [zero_mul] using h.mul_const ((q : ℝ) ^ L)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range p) ht

open Filter in
theorem normalized_smallSupport_tendsto_zero (L p : ℕ) :
    Tendsto (fun N : ℕ => ((wordsWithSupportBelow N L p).card : ℝ) / (N : ℝ) ^ p)
      atTop (nhds 0) := by
  apply squeeze_zero (fun N => by positivity) _ (normalized_support_bound_tendsto_zero L p)
  intro N
  have h : ((wordsWithSupportBelow N L p).card : ℝ) ≤
      ((∑ q ∈ Finset.range p, N ^ q * q ^ L : ℕ) : ℝ) := by
    exact_mod_cast card_wordsWithSupportBelow_le N L p
  have hd := div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ (N : ℝ) ^ p by positivity)
  convert hd using 1
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  ring

end CStarAbsorption
