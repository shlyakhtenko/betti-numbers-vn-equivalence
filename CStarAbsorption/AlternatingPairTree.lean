import CStarAbsorption.TreeLabels

/-! # Alternating signs determine the signs on a pair tree -/
namespace CStarAbsorption
variable {I : Type*}

def signAfter : ℕ → Bool → Bool
  | 0, s => s
  | n + 1, s => signAfter n (!s)

def SignedAlternating : Bool → List (I × Bool) → Prop
  | _, [] => True
  | s, a :: l => a.2 = s ∧ SignedAlternating (!s) l

theorem signAfter_twice (n : ℕ) (s : Bool) : signAfter (2 * n) s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simpa [signAfter] using ih

theorem signedAlternating_append (u v : List (I × Bool)) (s : Bool) :
    SignedAlternating s (u ++ v) ↔
      SignedAlternating s u ∧ SignedAlternating (signAfter u.length s) v := by
  induction u generalizing s with
  | nil => simp [SignedAlternating, signAfter]
  | cons a u ih => simp [SignedAlternating, signAfter, ih, and_assoc]

theorem pairTreeWord_alternating_node (i : I) (r s : Bool) (u v : Tree (I × Bool)) :
    SignedAlternating s (pairTreeWord (.node (i,r) u v)) ↔
      r = s ∧ SignedAlternating (!s) (pairTreeWord u) ∧
        SignedAlternating s (pairTreeWord v) := by
  simp only [pairTreeWord, SignedAlternating, signedAlternating_append,
    pairTreeWord_length, signAfter_twice, Bool.not_not]
  tauto

def alternatePairTree (s : Bool) : Tree I → Tree (I × Bool)
  | .nil => .nil
  | .node i u v => .node (i,s) (alternatePairTree (!s) u) (alternatePairTree s v)

theorem alternatePairTree_erase (t : Tree I) (s : Bool) :
    (alternatePairTree s t).map Prod.fst = t := by
  induction t generalizing s with
  | nil => rfl
  | node i u v hu hv => simp [alternatePairTree, Tree.map, hu, hv]

theorem alternatePairTree_alternating (t : Tree I) (s : Bool) :
    SignedAlternating s (pairTreeWord (alternatePairTree s t)) := by
  induction t generalizing s with
  | nil => trivial
  | node i u v hu hv =>
    exact (pairTreeWord_alternating_node i s s _ _).mpr ⟨rfl, hu (!s), hv s⟩

theorem alternatePairTree_unique (t : Tree (I × Bool)) (s : Bool)
    (h : SignedAlternating s (pairTreeWord t)) :
    alternatePairTree s (t.map Prod.fst) = t := by
  induction t generalizing s with
  | nil => rfl
  | node a u v hu hv =>
    rcases a with ⟨i,r⟩
    obtain ⟨rfl, hleft, hright⟩ := (pairTreeWord_alternating_node i r s u v).mp h
    simp only [Tree.map, alternatePairTree]
    rw [hu _ hleft, hv _ hright]

theorem alternatePairTree_distinct (t : Tree I) (s : Bool) :
    PairTreeDistinct (alternatePairTree s t) ↔ (treePreorder t).Nodup := by
  rw [pairTreeDistinct_iff_nodup, ← treePreorder_map, alternatePairTree_erase]

noncomputable def alternatingDistinctTreeEquiv (s : Bool) :
    {t : Tree I // (treePreorder t).Nodup} ≃
      {t : Tree (I × Bool) // PairTreeDistinct t ∧ SignedAlternating s (pairTreeWord t)} where
  toFun t := ⟨alternatePairTree s t.val,
    (alternatePairTree_distinct t.val s).mpr t.property, alternatePairTree_alternating t.val s⟩
  invFun t := ⟨t.val.map Prod.fst, by
    rw [treePreorder_map]
    exact (pairTreeDistinct_iff_nodup t.val).mp t.property.1⟩
  left_inv t := Subtype.ext (alternatePairTree_erase t.val s)
  right_inv t := Subtype.ext (alternatePairTree_unique t.val s t.property.2)

noncomputable def alternatingPairedWordEquiv [DecidableEq I] (s : Bool) :
    {t : Tree I // (treePreorder t).Nodup} ≃
      {l : List (I × Bool) // FreeGroup.mk l = 1 ∧
        (∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) ∧
        SignedAlternating s l} :=
  Equiv.ofBijective (fun t => ⟨pairTreeWord (alternatePairTree s t.val),
    pairTreeWord_eq_one _,
    pairTreeWord_paired _ ((alternatePairTree_distinct t.val s).mpr t.property),
    alternatePairTree_alternating t.val s⟩) (by
      constructor
      · intro t t' he
        have ht := (alternatePairTree_distinct t.val s).mpr t.property
        have ht' := (alternatePairTree_distinct t'.val s).mpr t'.property
        have htree := pairTreeWord_injective_distinct _ _ ht ht' (congrArg Subtype.val he)
        apply Subtype.ext
        have herase := congrArg (Tree.map Prod.fst) htree
        simpa only [alternatePairTree_erase] using herase
      · intro l
        obtain ⟨t, ht, hl⟩ := paired_identity_exists_tree l.val l.property.1 l.property.2.1
        have ha : SignedAlternating s (pairTreeWord t) := by rw [hl]; exact l.property.2.2
        have hn : (treePreorder (t.map Prod.fst)).Nodup := by
          rw [treePreorder_map]
          exact (pairTreeDistinct_iff_nodup t).mp ht
        refine ⟨⟨t.map Prod.fst, hn⟩, Subtype.ext ?_⟩
        change pairTreeWord (alternatePairTree s (t.map Prod.fst)) = l.val
        rw [alternatePairTree_unique t s ha, hl])

theorem alternatePairTree_numNodes (t : Tree I) (s : Bool) :
    (alternatePairTree s t).numNodes = t.numNodes := by
  have h := congrArg Tree.numNodes (alternatePairTree_erase t s)
  simpa only [tree_numNodes_map] using h

theorem alternatingPairedWord_length (t : Tree I) (s : Bool) :
    (pairTreeWord (alternatePairTree s t)).length = 2 * t.numNodes := by
  rw [pairTreeWord_length, alternatePairTree_numNodes]

end CStarAbsorption
