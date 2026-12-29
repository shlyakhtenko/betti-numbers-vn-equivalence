import CStarAbsorption.AlternatingPairTree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-! # Fixed-size tree shapes and injective labels -/
namespace CStarAbsorption
variable {I : Type*}

noncomputable def embeddingNodupListEquiv (n : ℕ) :
    (Fin n ↪ I) ≃ {l : List I // l.length = n ∧ l.Nodup} :=
  Equiv.ofBijective (fun f => ⟨List.ofFn f, List.length_ofFn, List.nodup_ofFn.mpr f.injective⟩) (by
    constructor
    · intro f g h
      apply Function.Embedding.ext
      exact congrFun (List.ofFn_injective (congrArg Subtype.val h))
    · rintro ⟨l, hlen, hnd⟩
      subst n
      exact ⟨⟨l.get, hnd.injective_get⟩, Subtype.ext (List.ofFn_get l)⟩)

theorem card_nodup_lists [Fintype I] (n : ℕ) :
    Nat.card {l : List I // l.length = n ∧ l.Nodup} = (Fintype.card I).descFactorial n := by
  classical
  rw [← Nat.card_congr (embeddingNodupListEquiv (I := I) n), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin]

noncomputable def fixedDistinctTreeShapeEquiv (n : ℕ) :
    {t : Tree I // t.numNodes = n ∧ (treePreorder t).Nodup} ≃
      (Tree.treesOfNumNodesEq n) × {l : List I // l.length = n ∧ l.Nodup} :=
  Equiv.ofBijective (fun t =>
    (⟨t.val.map (fun _ => ()), Tree.mem_treesOfNumNodesEq.mpr (by
      rw [tree_numNodes_map, t.property.1])⟩,
     ⟨treePreorder t.val, (treePreorder_length t.val).trans t.property.1, t.property.2⟩)) (by
    constructor
    · intro t t' he
      apply Subtype.ext
      apply tree_eq_of_shape_preorder t.val t'.val
      · exact congrArg (fun x => x.1.val) he
      · exact congrArg (fun x => x.2.val) he
    · rintro ⟨shape, l⟩
      have hs := Tree.mem_treesOfNumNodesEq.mp shape.property
      obtain ⟨t, ht, hl⟩ := tree_exists_shape_preorder shape.val l.val
        (l.property.1.trans hs.symm)
      have hn : t.numNodes = n := by
        have h := congrArg Tree.numNodes ht
        simpa only [tree_numNodes_map, hs] using h
      have hd : (treePreorder t).Nodup := by rw [hl]; exact l.property.2
      exact ⟨⟨t, hn, hd⟩, Prod.ext (Subtype.ext ht) (Subtype.ext hl)⟩)

theorem card_fixed_distinct_trees [Fintype I] (n : ℕ) :
    Nat.card {t : Tree I // t.numNodes = n ∧ (treePreorder t).Nodup} =
      catalan n * (Fintype.card I).descFactorial n := by
  rw [Nat.card_congr (fixedDistinctTreeShapeEquiv (I := I) n), Nat.card_prod,
    card_nodup_lists, Nat.card_eq_fintype_card, Fintype.card_coe,
    Tree.treesOfNumNodesEq_card_eq_catalan]

noncomputable def fixedAlternatingPairedWordEquiv [DecidableEq I] (n : ℕ) (s : Bool) :
    {t : Tree I // t.numNodes = n ∧ (treePreorder t).Nodup} ≃
      {l : List (I × Bool) // l.length = 2 * n ∧ FreeGroup.mk l = 1 ∧
        (∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) ∧
        SignedAlternating s l} :=
  Equiv.ofBijective (fun t => ⟨pairTreeWord (alternatePairTree s t.val),
    (alternatingPairedWord_length t.val s).trans (congrArg (2 * ·) t.property.1),
    pairTreeWord_eq_one _,
    pairTreeWord_paired _ ((alternatePairTree_distinct t.val s).mpr t.property.2),
    alternatePairTree_alternating t.val s⟩) (by
      constructor
      · intro t t' he
        have ht := (alternatePairTree_distinct t.val s).mpr t.property.2
        have ht' := (alternatePairTree_distinct t'.val s).mpr t'.property.2
        have htree := pairTreeWord_injective_distinct _ _ ht ht' (congrArg Subtype.val he)
        apply Subtype.ext
        have herase := congrArg (Tree.map Prod.fst) htree
        simpa only [alternatePairTree_erase] using herase
      · intro l
        obtain ⟨t, ht, hl⟩ := paired_identity_exists_tree l.val l.property.2.1
          l.property.2.2.1
        have ha : SignedAlternating s (pairTreeWord t) := by
          rw [hl]
          exact l.property.2.2.2
        have hn : (treePreorder (t.map Prod.fst)).Nodup := by
          rw [treePreorder_map]
          exact (pairTreeDistinct_iff_nodup t).mp ht
        have hsize : (t.map Prod.fst).numNodes = n := by
          have hlen := pairTreeWord_length t
          rw [hl, l.property.1] at hlen
          rw [tree_numNodes_map]
          omega
        refine ⟨⟨t.map Prod.fst, hsize, hn⟩, Subtype.ext ?_⟩
        change pairTreeWord (alternatePairTree s (t.map Prod.fst)) = l.val
        rw [alternatePairTree_unique t s ha, hl])

theorem card_alternating_paired_identity_words [Fintype I] [DecidableEq I] (n : ℕ) (s : Bool) :
    Nat.card {l : List (I × Bool) // l.length = 2 * n ∧ FreeGroup.mk l = 1 ∧
      (∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) ∧
      SignedAlternating s l} = catalan n * (Fintype.card I).descFactorial n := by
  rw [← Nat.card_congr (fixedAlternatingPairedWordEquiv (I := I) n s),
    card_fixed_distinct_trees]

open Filter in
theorem normalized_descFactorial_tendsto_one (p : ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial p : ℝ) / (N : ℝ) ^ p) atTop (nhds 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ht : Tendsto (fun N : ℕ =>
        (1 - (p : ℝ) / (N : ℝ)) * ((N.descFactorial p : ℝ) / (N : ℝ) ^ p))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))).mul ih
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (max p 1)] with N hN
    have hpN : p ≤ N := (le_max_left _ _).trans hN
    have hpos : 0 < N := lt_of_lt_of_le (by omega : 0 < max p 1) hN
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hpN, pow_succ]
    field_simp

open Filter in
theorem normalized_alternating_pair_count_tendsto_catalan (p : ℕ) (s : Bool) :
    Tendsto (fun N : ℕ =>
      (Nat.card {l : List (Fin N × Bool) // l.length = 2 * p ∧ FreeGroup.mk l = 1 ∧
        (∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) ∧
        SignedAlternating s l} : ℝ) / (N : ℝ) ^ p) atTop (nhds (catalan p : ℝ)) := by
  simp_rw [card_alternating_paired_identity_words, Fintype.card_fin, Nat.cast_mul, mul_div_assoc]
  simpa only [mul_one] using (normalized_descFactorial_tendsto_one p).const_mul (catalan p : ℝ)

end CStarAbsorption
