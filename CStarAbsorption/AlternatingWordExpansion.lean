import CStarAbsorption.PairTreeCounting
import CStarAbsorption.OrderedExpansion

/-! # Alternating tuple words and their scalar coefficients -/
namespace CStarAbsorption
variable {I : Type*}

def alternatingWord : Bool → List I → List (I × Bool)
  | _, [] => []
  | s, i :: l => (i,s) :: alternatingWord (!s) l

theorem alternatingWord_length (s : Bool) (l : List I) :
    (alternatingWord s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [alternatingWord, ih]

theorem alternatingWord_labels (s : Bool) (l : List I) :
    (alternatingWord s l).map Prod.fst = l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp [alternatingWord, ih]

theorem alternatingWord_alternating (s : Bool) (l : List I) :
    SignedAlternating s (alternatingWord s l) := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih => exact ⟨rfl, ih (!s)⟩

theorem alternatingWord_recover (s : Bool) (l : List (I × Bool))
    (h : SignedAlternating s l) : alternatingWord s (l.map Prod.fst) = l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨i,r⟩
    obtain ⟨rfl, ht⟩ := h
    simp [alternatingWord, ih _ ht]

theorem alternatingWord_ofFn (s : Bool) (n : ℕ) (x : Fin n → I) :
    alternatingWord s (List.ofFn x) = List.ofFn (fun i => (x i, signAfter i.val s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, alternatingWord, ih, signAfter, Fin.val_zero, Fin.val_succ]

theorem orderedProduct_alternating_even {R : Type*} [Monoid R] (p : ℕ) (A B : R) :
    orderedProduct (fun i : Fin (2 * p) => if signAfter i.val true then A else B) = (A * B) ^ p := by
  induction p with
  | zero => simp [orderedProduct_zero]
  | succ p ih =>
    rw [Nat.mul_succ, orderedProduct_succ, orderedProduct_succ]
    simpa [signAfter, pow_succ', mul_assoc] using congrArg (fun x => A * (B * x)) ih

theorem pairTreeWord_coefficient {R : Type*} [CommMonoid R] (c : I → R)
    (hc : ∀ i, c i * c i = 1) (t : Tree (I × Bool)) :
    ((pairTreeWord t).map (fun x => c x.1)).prod = 1 := by
  induction t with
  | nil => rfl
  | node a u v hu hv =>
    rcases a with ⟨i,s⟩
    simp [pairTreeWord, List.prod_append, hu, hv, hc]

theorem paired_identity_coefficient [DecidableEq I] {R : Type*} [CommMonoid R]
    (c : I → R) (hc : ∀ i, c i * c i = 1) (l : List (I × Bool))
    (hid : FreeGroup.mk l = 1)
    (hp : ∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) :
    (l.map (fun x => c x.1)).prod = 1 := by
  obtain ⟨t, _, ht⟩ := paired_identity_exists_tree l hid hp
  rw [← ht]
  exact pairTreeWord_coefficient c hc t

theorem alternating_tuple_coefficient [DecidableEq I] {R : Type*} [CommMonoid R]
    (c : I → R) (hc : ∀ i, c i * c i = 1) (n : ℕ) (x : Fin n → I) (s : Bool)
    (hid : FreeGroup.mk (alternatingWord s (List.ofFn x)) = 1)
    (hp : ∀ j ∈ (alternatingWord s (List.ofFn x)).map Prod.fst,
      (alternatingWord s (List.ofFn x)).count (j,true) = 1 ∧
      (alternatingWord s (List.ofFn x)).count (j,false) = 1) :
    orderedProduct (fun i => c (x i)) = 1 := by
  have h := paired_identity_coefficient c hc _ hid hp
  rw [alternatingWord_ofFn] at h
  simpa only [List.map_ofFn, orderedProduct] using h

open Complementation in
theorem trace_alternating_power_regular {G : Type*} [Group G] [DecidableEq G] [Fintype I]
    (p : ℕ) (c : I → ℂ) (z : I → G) :
    groupVectorFunctionalCLM G
      (((∑ j : I, c j • leftRegularOperator (z j)) *
        (∑ j : I, c j • leftRegularOperator (z j)⁻¹)) ^ p) =
      ∑ x : Fin (2 * p) → I, orderedProduct (fun i => c (x i)) *
        (if signedWordEval z (alternatingWord true (List.ofFn x)) = 1 then 1 else 0) := by
  rw [← orderedProduct_alternating_even]
  have he : orderedProduct (fun i : Fin (2 * p) =>
      if signAfter i.val true then ∑ j : I, c j • leftRegularOperator (z j)
      else ∑ j : I, c j • leftRegularOperator (z j)⁻¹) =
      orderedProduct (fun i : Fin (2 * p) => ∑ j : I,
        c j • leftRegularOperator (if signAfter i.val true then z j else (z j)⁻¹)) := by
    congr 1
    funext i
    cases signAfter i.val true <;> simp
  rw [he, trace_orderedProduct_sum_regular]
  simp_rw [alternatingWord_ofFn, signedWordEval_ofFn]

open Complementation in
theorem trace_sum_mul_star_power {G : Type*} [Group G] [DecidableEq G] [Fintype I]
    (p : ℕ) (c : I → ℂ) (z : I → G) (hc : ∀ j, star (c j) = c j) :
    groupVectorFunctionalCLM G
      (((∑ j : I, c j • leftRegularOperator (z j)) *
        star (∑ j : I, c j • leftRegularOperator (z j))) ^ p) =
      ∑ x : Fin (2 * p) → I, orderedProduct (fun i => c (x i)) *
        (if signedWordEval z (alternatingWord true (List.ofFn x)) = 1 then 1 else 0) := by
  simp only [star_sum, star_smul, hc, ContinuousLinearMap.star_eq_adjoint,
    leftRegularOperator_adjoint]
  exact trace_alternating_power_regular p c z

end CStarAbsorption
