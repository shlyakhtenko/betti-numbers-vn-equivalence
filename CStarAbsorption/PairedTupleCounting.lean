import CStarAbsorption.AlternatingWordExpansion

/-! # Transferring the paired-word enumeration to finite tuples -/
namespace CStarAbsorption
variable {I : Type*}

theorem alternating_tuple_injective (n : ℕ) (s : Bool) :
    Function.Injective (fun x : Fin n → I => alternatingWord s (List.ofFn x)) := by
  intro x y h
  have he := congrArg (List.map Prod.fst) h
  simp only [alternatingWord_labels] at he
  exact List.ofFn_injective he

theorem alternating_tuple_surjective (n : ℕ) (s : Bool) (l : List (I × Bool))
    (hlen : l.length = n) (ha : SignedAlternating s l) :
    ∃ x : Fin n → I, alternatingWord s (List.ofFn x) = l := by
  subst n
  refine ⟨fun i => (l.get i).1, ?_⟩
  have he : List.ofFn (fun i => (l.get i).1) = l.map Prod.fst := by
    simpa only [List.map_ofFn] using congrArg (List.map Prod.fst) (List.ofFn_get l)
  rw [he, alternatingWord_recover s l ha]

def FreePairedTuple [DecidableEq I] (p : ℕ) (s : Bool) (x : Fin (2 * p) → I) : Prop :=
  FreeGroup.mk (alternatingWord s (List.ofFn x)) = 1 ∧
    ∀ j ∈ (alternatingWord s (List.ofFn x)).map Prod.fst,
      (alternatingWord s (List.ofFn x)).count (j,true) = 1 ∧
      (alternatingWord s (List.ofFn x)).count (j,false) = 1

noncomputable def pairedTupleWordEquiv [DecidableEq I] (p : ℕ) (s : Bool) :
    {x : Fin (2 * p) → I // FreePairedTuple p s x} ≃
      {l : List (I × Bool) // l.length = 2 * p ∧ FreeGroup.mk l = 1 ∧
        (∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) ∧
        SignedAlternating s l} :=
  Equiv.ofBijective (fun x => ⟨alternatingWord s (List.ofFn x.val),
    by simp [alternatingWord_length], x.property.1, x.property.2,
    alternatingWord_alternating s _⟩) (by
      constructor
      · intro x y h
        exact Subtype.ext (alternating_tuple_injective _ s (congrArg Subtype.val h))
      · intro l
        obtain ⟨x,hx⟩ := alternating_tuple_surjective _ s l.val l.property.1 l.property.2.2.2
        have hp : FreePairedTuple p s x := by
          unfold FreePairedTuple
          rw [hx]
          exact ⟨l.property.2.1, l.property.2.2.1⟩
        exact ⟨⟨x,hp⟩, Subtype.ext hx⟩)

theorem card_freePairedTuple [Fintype I] [DecidableEq I] (p : ℕ) (s : Bool) :
    Nat.card {x : Fin (2 * p) → I // FreePairedTuple p s x} =
      catalan p * (Fintype.card I).descFactorial p := by
  rw [Nat.card_congr (pairedTupleWordEquiv (I := I) p s), card_alternating_paired_identity_words]

noncomputable def freePairedTuples [Fintype I] [DecidableEq I] (p : ℕ) (s : Bool) :
    Finset (Fin (2 * p) → I) := by
  classical
  exact Finset.univ.filter (FreePairedTuple p s)

theorem card_freePairedTuples [Fintype I] [DecidableEq I] (p : ℕ) (s : Bool) :
    (freePairedTuples (I := I) p s).card = catalan p * (Fintype.card I).descFactorial p := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, freePairedTuples] using
    card_freePairedTuple (I := I) p s

theorem freePairedTuple_eval [DecidableEq I] {G : Type*} [Group G] (z : I → G)
    (p : ℕ) (s : Bool) (x : Fin (2 * p) → I) (h : FreePairedTuple p s x) :
    signedWordEval z (alternatingWord s (List.ofFn x)) = 1 := by
  rw [signedWordEval_eq_lift_mk, h.1, map_one]

theorem sum_freePairedTuples [Fintype I] [DecidableEq I] {G : Type*} [Group G] [DecidableEq G]
    (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ) (hc : ∀ i, c i * c i = 1) :
    (∑ x ∈ freePairedTuples (I := I) p s, orderedProduct (fun i => c (x i)) *
      (if signedWordEval z (alternatingWord s (List.ofFn x)) = 1 then 1 else 0)) =
      (catalan p * (Fintype.card I).descFactorial p : ℕ) := by
  classical
  have hterm : ∀ x ∈ freePairedTuples (I := I) p s,
      orderedProduct (fun i => c (x i)) *
        (if signedWordEval z (alternatingWord s (List.ofFn x)) = 1 then (1 : ℂ) else 0) = 1 := by
    intro x hx
    have hp : FreePairedTuple p s x := (Finset.mem_filter.mp hx).2
    rw [freePairedTuple_eval z p s x hp, if_pos rfl, mul_one]
    exact alternating_tuple_coefficient c hc _ x s hp.1 hp.2
  rw [Finset.sum_congr rfl hterm]
  simp [card_freePairedTuples]

theorem paired_counts_length [DecidableEq I] (l : List (I × Bool))
    (hp : ∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) :
    2 * (l.map Prod.fst).toFinset.card = l.length := by
  calc
    _ = ∑ _j ∈ (l.map Prod.fst).toFinset, 2 := by simp [Nat.mul_comm]
    _ = ∑ j ∈ (l.map Prod.fst).toFinset, (l.map Prod.fst).count j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨ht,hf⟩ := hp j (List.mem_toFinset.mp hj)
      rw [label_count_eq_signed_counts, ht, hf]
    _ = _ := sum_label_counts l

theorem freePairedTuple_support [Fintype I] [DecidableEq I] (p : ℕ) (s : Bool)
    (x : Fin (2 * p) → I) (h : FreePairedTuple p s x) : (Finset.univ.image x).card = p := by
  have hl := paired_counts_length _ h.2
  have hs : (List.ofFn x).toFinset = Finset.univ.image x := by
    ext j
    simp
  rw [alternatingWord_labels, alternatingWord_length, List.length_ofFn, hs] at hl
  omega

theorem freePairedTuple_iff_identity_support [Fintype I] [DecidableEq I]
    (p : ℕ) (s : Bool) (x : Fin (2 * p) → I) :
    FreePairedTuple p s x ↔
      FreeGroup.mk (alternatingWord s (List.ofFn x)) = 1 ∧ (Finset.univ.image x).card = p := by
  constructor
  · intro h
    exact ⟨h.1, freePairedTuple_support p s x h⟩
  · rintro ⟨hid, hsize⟩
    refine ⟨hid, ?_⟩
    have hbalance : ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0 := by
      intro j
      rw [signedDegree_eq_counts, freeWord_identity_counts _ hid j]
      omega
    have hs : (List.ofFn x).toFinset = Finset.univ.image x := by ext j; simp
    have hlen : 2 * ((alternatingWord s (List.ofFn x)).map Prod.fst).toFinset.card =
        (alternatingWord s (List.ofFn x)).length := by
      rw [alternatingWord_labels, alternatingWord_length, List.length_ofFn, hs, hsize]
    exact balanced_maximal_support_counts _ hbalance hlen

end CStarAbsorption
