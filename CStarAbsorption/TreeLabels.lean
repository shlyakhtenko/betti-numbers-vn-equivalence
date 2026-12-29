import CStarAbsorption.PairTree

/-! # Preorder labels and distinctness of pair trees -/
namespace CStarAbsorption
variable {α β I : Type*}

def treePreorder : Tree α → List α
  | .nil => []
  | .node a u v => a :: (treePreorder u ++ treePreorder v)

theorem treePreorder_length (t : Tree α) : (treePreorder t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a u v hu hv => simp [treePreorder, hu, hv, Nat.add_comm]

theorem treePreorder_map (f : α → β) (t : Tree α) :
    treePreorder (t.map f) = (treePreorder t).map f := by
  induction t with
  | nil => rfl
  | node a u v hu hv => simp [Tree.map, treePreorder, hu, hv]

theorem pairTreeWord_label_mem (t : Tree (I × Bool)) (i : I) :
    i ∈ (pairTreeWord t).map Prod.fst ↔ i ∈ (treePreorder t).map Prod.fst := by
  induction t with
  | nil => simp [pairTreeWord, treePreorder]
  | node a u v hu hv =>
    rcases a with ⟨j,s⟩
    simp only [pairTreeWord, treePreorder, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append, hu, hv]
    tauto

theorem pairTreeDistinct_iff_nodup (t : Tree (I × Bool)) :
    PairTreeDistinct t ↔ ((treePreorder t).map Prod.fst).Nodup := by
  induction t with
  | nil => simp [PairTreeDistinct, treePreorder]
  | node a u v hu hv =>
    rcases a with ⟨i,s⟩
    have hf : (∀ x ∈ pairTreeWord u ++ pairTreeWord v, x.1 ≠ i) ↔
        i ∉ (pairTreeWord u).map Prod.fst ∧ i ∉ (pairTreeWord v).map Prod.fst := by
      constructor
      · intro h
        constructor
        · intro hi
          obtain ⟨x,hx,hxi⟩ := List.mem_map.mp hi
          exact h x (List.mem_append_left _ hx) hxi
        · intro hi
          obtain ⟨x,hx,hxi⟩ := List.mem_map.mp hi
          exact h x (List.mem_append_right _ hx) hxi
      · rintro ⟨hu,hv⟩ x hx he
        rcases List.mem_append.mp hx with hx | hx
        · exact hu (List.mem_map.mpr ⟨x,hx,he⟩)
        · exact hv (List.mem_map.mpr ⟨x,hx,he⟩)
    change (_ ∧ _ ∧ PairTreeDistinct u ∧ PairTreeDistinct v) ↔ _
    rw [hf]
    simp only [pairTreeWord_label_mem, hu, hv,
      treePreorder, List.map_cons, List.map_append, List.nodup_cons,
      List.mem_append, not_or, List.nodup_append', List.disjoint_left]
    tauto

theorem tree_numNodes_map (f : α → β) (t : Tree α) : (t.map f).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node a u v hu hv => simp [Tree.map, hu, hv]

theorem tree_eq_of_shape_preorder (t t' : Tree α)
    (hs : t.map (fun _ => ()) = t'.map (fun _ => ()))
    (hl : treePreorder t = treePreorder t') : t = t' := by
  induction t generalizing t' with
  | nil =>
    cases t' with
    | nil => rfl
    | node a u v => simp [Tree.map] at hs
  | node a u v ihu ihv =>
    cases t' with
    | nil => simp [Tree.map] at hs
    | node b u' v' =>
      simp only [Tree.map, Tree.node.injEq, true_and] at hs
      simp only [treePreorder, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      have hn : (treePreorder u).length = (treePreorder u').length := by
        have h := congrArg Tree.numNodes hs.1
        simpa [tree_numNodes_map, treePreorder_length] using h
      obtain ⟨hu,hv⟩ := List.append_inj hl hn
      rw [ihu u' hs.1 hu, ihv v' hs.2 hv]

theorem tree_exists_shape_preorder (shape : Tree Unit) (l : List α)
    (hlen : l.length = shape.numNodes) :
    ∃ t : Tree α, t.map (fun _ => ()) = shape ∧ treePreorder t = l := by
  induction shape generalizing l with
  | nil =>
    have he : l = [] := List.length_eq_zero_iff.mp hlen
    subst l
    exact ⟨.nil, rfl, rfl⟩
  | node a u v ihu ihv =>
    cases a
    cases l with
    | nil => simp at hlen
    | cons b l =>
      have hl : l.length = u.numNodes + v.numNodes := by
        simp only [List.length_cons, Tree.numNodes] at hlen
        omega
      have hleft : (l.take u.numNodes).length = u.numNodes := by
        simp only [List.length_take]
        omega
      have hright : (l.drop u.numNodes).length = v.numNodes := by
        simp only [List.length_drop]
        omega
      obtain ⟨tu, hsu, hlu⟩ := ihu (l.take u.numNodes) hleft
      obtain ⟨tv, hsv, hlv⟩ := ihv (l.drop u.numNodes) hright
      refine ⟨.node b tu tv, ?_, ?_⟩
      · simp [Tree.map, hsu, hsv]
      · simp [treePreorder, hlu, hlv]

noncomputable def treeShapePreorderEquiv (shape : Tree Unit) :
    {t : Tree α // t.map (fun _ => ()) = shape} ≃
      {l : List α // l.length = shape.numNodes} :=
  Equiv.ofBijective (fun t => ⟨treePreorder t.val, by
    rw [treePreorder_length, ← tree_numNodes_map (fun _ : α => ()) t.val, t.property]⟩) (by
      constructor
      · intro t t' he
        apply Subtype.ext
        exact tree_eq_of_shape_preorder t.val t'.val (t.property.trans t'.property.symm)
          (congrArg Subtype.val he)
      · intro l
        obtain ⟨t, ht, hl⟩ := tree_exists_shape_preorder shape l.val l.property
        exact ⟨⟨t, ht⟩, Subtype.ext hl⟩)

noncomputable def distinctPairTreeShapeEquiv (shape : Tree Unit) :
    {t : Tree (I × Bool) // t.map (fun _ => ()) = shape ∧ PairTreeDistinct t} ≃
      {l : List (I × Bool) // l.length = shape.numNodes ∧ (l.map Prod.fst).Nodup} :=
  Equiv.ofBijective (fun t => ⟨treePreorder t.val, by
    constructor
    · rw [treePreorder_length, ← tree_numNodes_map (fun _ : I × Bool => ()) t.val,
        t.property.1]
    · exact (pairTreeDistinct_iff_nodup t.val).mp t.property.2⟩) (by
      constructor
      · intro t t' he
        apply Subtype.ext
        exact tree_eq_of_shape_preorder t.val t'.val (t.property.1.trans t'.property.1.symm)
          (congrArg Subtype.val he)
      · intro l
        obtain ⟨t, ht, hl⟩ := tree_exists_shape_preorder shape l.val l.property.1
        have hd : PairTreeDistinct t := (pairTreeDistinct_iff_nodup t).mpr (by
          rw [hl]
          exact l.property.2)
        exact ⟨⟨t, ht, hd⟩, Subtype.ext hl⟩)

end CStarAbsorption
