import CStarAbsorption.PairedTupleCounting

/-! # Comparing relations on a freely generating support -/
namespace CStarAbsorption
variable {I J G : Type*} [Group G]

theorem signedWordEval_relabel (z : I → G) (f : J → I) (l : List (J × Bool)) :
    signedWordEval z (l.map (fun a => (f a.1,a.2))) = signedWordEval (z ∘ f) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with ⟨j,s⟩; simp [signedWordEval, ih, Function.comp_def]

theorem free_relation_relabel (z : I → G) (f : J → I)
    (hf : Function.Injective (FreeGroup.lift (z ∘ f))) (l : List (J × Bool)) :
    signedWordEval z (l.map (fun a => (f a.1,a.2))) = 1 ↔
      FreeGroup.mk (l.map (fun a => (f a.1,a.2))) = 1 := by
  constructor
  · intro h
    rw [signedWordEval_relabel, signedWordEval_eq_lift_mk] at h
    have he : FreeGroup.mk l = 1 := hf (by simpa only [map_one] using h)
    rw [← FreeGroup.map.mk, he, map_one]
  · intro h
    rw [signedWordEval_eq_lift_mk, h, map_one]

theorem alternatingWord_relabel (s : Bool) (f : J → I) (n : ℕ) (x : Fin n → J) :
    alternatingWord s (List.ofFn (f ∘ x)) =
      (alternatingWord s (List.ofFn x)).map (fun a => (f a.1,a.2)) := by
  simp only [alternatingWord_ofFn, List.map_ofFn, Function.comp_def]

theorem tuple_relation_of_free_support (z : I → G) (S : Set I)
    (hfree : Function.Injective (FreeGroup.lift (fun i : S => z i.val)))
    (n : ℕ) (x : Fin n → I) (hx : ∀ i, x i ∈ S) (s : Bool) :
    signedWordEval z (alternatingWord s (List.ofFn x)) = 1 ↔
      FreeGroup.mk (alternatingWord s (List.ofFn x)) = 1 := by
  let y : Fin n → S := fun i => ⟨x i, hx i⟩
  have he : x = Subtype.val ∘ y := rfl
  rw [he, alternatingWord_relabel]
  exact free_relation_relabel z Subtype.val hfree _

def TupleSupportFree [DecidableEq I] (z : I → G) {n : ℕ} (x : Fin n → I) : Prop :=
  Function.Injective (FreeGroup.lift (fun i : {j // j ∈ Finset.univ.image x} => z i.val))

theorem tupleSupportFree_relation [DecidableEq I] (z : I → G) (n : ℕ) (x : Fin n → I)
    (hfree : TupleSupportFree z x) (s : Bool) :
    signedWordEval z (alternatingWord s (List.ofFn x)) = 1 ↔
      FreeGroup.mk (alternatingWord s (List.ofFn x)) = 1 := by
  apply tuple_relation_of_free_support z (↑(Finset.univ.image x) : Set I) hfree n x
  intro i
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem alternating_tuple_support [DecidableEq I] (n : ℕ) (x : Fin n → I) (s : Bool) :
    ((alternatingWord s (List.ofFn x)).map Prod.fst).toFinset = Finset.univ.image x := by
  rw [alternatingWord_labels]
  ext j
  simp

theorem balanced_tuple_support_le [DecidableEq I] (p : ℕ) (x : Fin (2 * p) → I) (s : Bool)
    (h : ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0) :
    (Finset.univ.image x).card ≤ p := by
  have hb := balanced_support_bound _ h
  rw [alternating_tuple_support, alternatingWord_length, List.length_ofFn] at hb
  omega

theorem free_identity_tuple_support_le [DecidableEq I] (p : ℕ) (x : Fin (2 * p) → I)
    (s : Bool) (h : FreeGroup.mk (alternatingWord s (List.ofFn x)) = 1) :
    (Finset.univ.image x).card ≤ p := by
  apply balanced_tuple_support_le p x s
  intro j
  rw [signedDegree_eq_counts, freeWord_identity_counts _ h j]
  omega

noncomputable abbrev freePairedTupleDecidable [DecidableEq I]
    (p : ℕ) (s : Bool) (x : Fin (2 * p) → I) : Decidable (FreePairedTuple p s x) :=
  Classical.propDecidable _
attribute [local instance] freePairedTupleDecidable

theorem good_support_moment_term [Fintype I] [DecidableEq I] [DecidableEq G]
    (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ) (hc : ∀ i, c i * c i = 1)
    (x : Fin (2 * p) → I) (hfree : TupleSupportFree z x)
    (hsize : p ≤ (Finset.univ.image x).card) :
    orderedProduct (fun i => c (x i)) *
      (if signedWordEval z (alternatingWord s (List.ofFn x)) = 1 then (1 : ℂ) else 0) =
      if FreePairedTuple p s x then 1 else 0 := by
  classical
  by_cases hr : signedWordEval z (alternatingWord s (List.ofFn x)) = 1
  · have hid := (tupleSupportFree_relation z _ x hfree s).mp hr
    have he : (Finset.univ.image x).card = p :=
      le_antisymm (free_identity_tuple_support_le p x s hid) hsize
    have hp := (freePairedTuple_iff_identity_support p s x).mpr ⟨hid, he⟩
    rw [if_pos hr, if_pos hp, mul_one]
    exact alternating_tuple_coefficient c hc _ x s hp.1 hp.2
  · have hp : ¬ FreePairedTuple p s x := fun h => hr (freePairedTuple_eval z p s x h)
    rw [if_neg hr, if_neg hp, mul_zero]

theorem supermaximal_moment_term_zero [DecidableEq I] [DecidableEq G]
    (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ) (x : Fin (2 * p) → I)
    (hbalance : signedWordEval z (alternatingWord s (List.ofFn x)) = 1 →
      ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (hsize : p < (Finset.univ.image x).card) :
    orderedProduct (fun i => c (x i)) *
      (if signedWordEval z (alternatingWord s (List.ofFn x)) = 1 then (1 : ℂ) else 0) = 0 := by
  have hr : signedWordEval z (alternatingWord s (List.ofFn x)) ≠ 1 := by
    intro h
    exact (not_le_of_gt hsize) (balanced_tuple_support_le p x s (hbalance h))
  rw [if_neg hr, mul_zero]

theorem moment_term_agrees_outside_errors [Fintype I] [DecidableEq I] [DecidableEq G]
    (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ) (hc : ∀ i, c i * c i = 1)
    (x : Fin (2 * p) → I)
    (hbalance : signedWordEval z (alternatingWord s (List.ofFn x)) = 1 →
      ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (hout : ¬ ((Finset.univ.image x).card < p ∨
      ((Finset.univ.image x).card = p ∧ ¬ TupleSupportFree z x))) :
    orderedProduct (fun i => c (x i)) *
      (if signedWordEval z (alternatingWord s (List.ofFn x)) = 1 then (1 : ℂ) else 0) =
      if FreePairedTuple p s x then 1 else 0 := by
  have hsize : p ≤ (Finset.univ.image x).card := by omega
  by_cases he : (Finset.univ.image x).card = p
  · have hf : TupleSupportFree z x := by tauto
    exact good_support_moment_term p s z c hc x hf hsize
  · have hgt : p < (Finset.univ.image x).card := by omega
    have hp : ¬ FreePairedTuple p s x := fun h => he (freePairedTuple_support p s x h)
    rw [supermaximal_moment_term_zero p s z c x hbalance hgt, if_neg hp]

end CStarAbsorption
