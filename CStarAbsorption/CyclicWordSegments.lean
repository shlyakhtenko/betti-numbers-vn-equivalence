import CStarAbsorption.WordCentering
import CStarAbsorption.CenteredSegments
import Mathlib.Data.List.Chain

/-! # Turning cyclic indexed words into centered segments -/
namespace CStarAbsorption

variable {I A : Type*} [Ring A] [Algebra ℂ A]

omit [Ring A] [Algebra ℂ A] in
theorem factorWordCyclic_isChain {w : List (I × A)} (hw : FactorWordCyclic w) :
    w.IsChain (fun a b => a.1 ≠ b.1) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b p q he hab
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  change i = j at hab
  subst j
  exact hw.1 p q i a b he

theorem centeredSegment_of_chain (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (a : I × A) (l : List (I × A)) (hv : FactorWordValid S (a :: l))
    (hc : ∀ t ∈ a :: l, φ t.2 = 0) (hh : (a :: l).IsChain (fun a b => a.1 ≠ b.1)) :
    CenteredSegment S φ a.1 ((a :: l).getLast (by simp)).1 (factorWordValue (a :: l)) := by
  induction l generalizing a with
  | nil => simpa [factorWordValue] using
      CenteredSegment.single a.1 a.2 (hv a (by simp)) (hc a (by simp))
  | cons b l ih =>
    have ht := ih b (fun t ht => hv t (List.mem_cons_of_mem a ht))
      (fun t ht => hc t (List.mem_cons_of_mem a ht)) hh.tail
    exact CenteredSegment.cons a.1 a.2 (hv a (by simp)) (hc a (by simp)) ht
      (List.isChain_cons_cons.mp hh).1

omit [Ring A] [Algebra ℂ A] in
theorem factorWordCyclic_closedChain (a b : I × A) (l : List (I × A))
    (hc : FactorWordCyclic (a :: b :: l)) :
    ((a :: b :: l) ++ [a]).IsChain (fun a b => a.1 ≠ b.1) := by
  apply (factorWordCyclic_isChain hc).append (.singleton a)
  intro z hz y hy
  have hy' : y = a := by simpa [eq_comm] using hy
  subst y
  have hz' : z ∈ (b :: l).getLast? := by simpa only [List.getLast?_cons_cons] using hz
  have he := List.dropLast_append_getLast? z hz'
  intro hi
  obtain ⟨i, a⟩ := a
  obtain ⟨j, z⟩ := z
  change j = i at hi
  subst j
  exact hc.2 (b :: l).dropLast i a z (congrArg (List.cons (i, a)) he.symm)

theorem closedChain_rotate_cut {X : Type*} {R : X → X → Prop}
    (b a : X) (p q : List X) (h : ((b :: (p ++ a :: q)) ++ [b]).IsChain R) :
    ((a :: (q ++ b :: p)) ++ [a]).IsChain R := by
  have hs := (List.isChain_cons_split (a := b) (c := a) (l₁ := p) (l₂ := q ++ [b])).mp
    (by simpa only [List.append_assoc, List.cons_append] using h)
  have ht := List.IsChain.append_overlap (l₁ := a :: q) (l₂ := [b]) (l₃ := p ++ [a])
    (by simpa only [List.cons_append] using hs.2)
    (by simpa only [List.singleton_append] using hs.1) (by simp)
  simpa only [List.append_assoc, List.cons_append, List.singleton_append] using ht

omit [Ring A] [Algebra ℂ A] in
theorem factorWordCyclic_closedChain_cons (a : I × A) (l : List (I × A))
    (hl : l ≠ []) (hc : FactorWordCyclic (a :: l)) :
    ((a :: l) ++ [a]).IsChain (fun a b => a.1 ≠ b.1) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons b l => exact factorWordCyclic_closedChain a b l hc

omit [Ring A] [Algebra ℂ A] in
theorem factorWordCyclic_cut_closedChain (p q : List (I × A)) (a : I × A)
    (hc : FactorWordCyclic (p ++ a :: q)) (hlen : 2 ≤ (p ++ a :: q).length) :
    ((a :: (q ++ p)) ++ [a]).IsChain (fun a b => a.1 ≠ b.1) := by
  cases p with
  | nil =>
    simpa only [List.append_nil] using factorWordCyclic_closedChain_cons a q
      (by intro h; simp [h] at hlen) hc
  | cons b p =>
    exact closedChain_rotate_cut b a p q
      (factorWordCyclic_closedChain_cons b (p ++ a :: q) (by simp) hc)

theorem bool_cycle_middle_segment (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (a k b l : Bool × A) (m : List (Bool × A))
    (hv : FactorWordValid S (b :: m)) (hc : ∀ t ∈ b :: m, φ t.2 = 0)
    (hh : (a :: k :: b :: (m ++ [l, a])).IsChain (fun u v => u.1 ≠ v.1)) :
    CenteredSegment S φ a.1 a.1 (factorWordValue (b :: m)) := by
  have hak := (List.isChain_cons_cons.mp hh).1
  have hkb := (List.isChain_cons_cons.mp hh.tail).1
  have hba : b.1 = a.1 := by
    cases ha : a.1 <;> cases hk : k.1 <;> cases hb : b.1 <;> simp_all
  have hm : ((b :: m) ++ [l, a]).IsChain (fun u v => u.1 ≠ v.1) := hh.tail.tail
  have hs := List.isChain_append.mp hm
  have hla := (List.isChain_pair.mp hs.2.1)
  have hgl := hs.2.2 ((b :: m).getLast (by simp)) (List.getLast_mem_getLast? (by simp))
    l (by simp)
  have hga : ((b :: m).getLast (by simp)).1 = a.1 := by
    cases hg : ((b :: m).getLast (by simp)).1 <;> cases hl : l.1 <;>
      cases ha : a.1 <;> simp_all
  simpa only [hba, hga] using centeredSegment_of_chain S φ b m hv hc hs.1

theorem list_three_decomposition {X : Type*} (w : List X) (hw : 3 ≤ w.length) :
    ∃ k b m l, w = k :: b :: (m ++ [l]) := by
  cases w with
  | nil => simp at hw
  | cons k w =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      cases w with
      | nil => simp at hw
      | cons c r =>
        exact ⟨k, b, (c :: r).dropLast, (c :: r).getLast (by simp),
          congrArg (fun v => k :: b :: v) (List.dropLast_append_getLast (by simp)).symm⟩

theorem bool_cyclic_cut_segment (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (p q : List (Bool × A)) (a : Bool × A)
    (hv : FactorWordValid S (p ++ a :: q)) (hz : ∀ t ∈ p ++ a :: q, φ t.2 = 0)
    (hc : FactorWordCyclic (p ++ a :: q)) (hlen : 4 ≤ (p ++ a :: q).length) :
    ∃ k l x : A, k ∈ S (!a.1) ∧ l ∈ S (!a.1) ∧ φ k = 0 ∧ φ l = 0 ∧
      CenteredSegment S φ a.1 a.1 x ∧ factorWordValue (q ++ p) = k * x * l := by
  have hh := factorWordCyclic_cut_closedChain p q a hc (by omega)
  obtain ⟨k, b, m, l, he⟩ := list_three_decomposition (q ++ p) (by
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega)
  have hm (t : Bool × A) (ht : t ∈ a :: (q ++ p)) : t ∈ p ++ a :: q := by
    simpa only [List.mem_append, List.mem_cons, or_assoc, or_comm, or_left_comm] using ht
  have hv' : FactorWordValid S (a :: k :: b :: (m ++ [l])) := by
    intro t ht
    exact hv t (hm t (by simpa only [he] using ht))
  have hz' : ∀ t ∈ a :: k :: b :: (m ++ [l]), φ t.2 = 0 := by
    intro t ht
    exact hz t (hm t (by simpa only [he] using ht))
  have hh' : (a :: k :: b :: (m ++ [l, a])).IsChain (fun u v => u.1 ≠ v.1) := by
    simpa only [he, List.cons_append, List.append_assoc, List.singleton_append] using hh
  have hak := (List.isChain_cons_cons.mp hh').1
  have hla := (List.isChain_cons_append_cons_cons.mp hh'.tail.tail).2.1
  have hkidx : k.1 = !a.1 := by
    cases hk : k.1 <;> cases ha : a.1 <;> simp_all
  have hlidx : l.1 = !a.1 := by
    cases hl : l.1 <;> cases ha : a.1 <;> simp_all
  have hmid (t : Bool × A) (ht : t ∈ b :: m) : t ∈ a :: k :: b :: (m ++ [l]) :=
    List.mem_cons_of_mem a (List.mem_cons_of_mem k (List.mem_append_left [l] ht))
  have hseg := bool_cycle_middle_segment S φ a k b l m
    (fun t ht => hv' t (hmid t ht)) (fun t ht => hz' t (hmid t ht)) hh'
  refine ⟨k.2, l.2, factorWordValue (b :: m), ?_, ?_, hz' k (by simp), hz' l (by simp),
    hseg, ?_⟩
  · simpa only [hkidx] using hv' k (by simp)
  · simpa only [hlidx] using hv' l (by simp)
  · simp only [he, factorWordValue, List.map_cons, List.map_append, List.prod_append,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc]

omit [Ring A] [Algebra ℂ A] in
theorem bool_cyclic_length_two_or_four (w : List (Bool × A))
    (hc : FactorWordCyclic w) (hlen : 2 ≤ w.length) : w.length = 2 ∨ 4 ≤ w.length := by
  cases w with
  | nil => simp at hlen
  | cons a w =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      cases w with
      | nil => exact Or.inl rfl
      | cons c r =>
        cases r with
        | nil =>
          have hh := factorWordCyclic_closedChain a b [c] hc
          cases ha : a.1 <;> cases hb : b.1 <;> cases hc' : c.1 <;> simp_all
        | cons d r => right; simp only [List.length_cons]; omega

theorem free_cyclic_cut_insertion (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily S φ) (hφ : φ 1 = 1)
    (p q : List (Bool × A)) (a : Bool × A)
    (hv : FactorWordValid S (p ++ a :: q)) (hz : ∀ t ∈ p ++ a :: q, φ t.2 = 0)
    (hc : FactorWordCyclic (p ++ a :: q)) (hlen : 4 ≤ (p ++ a :: q).length)
    (u s v : A) (hu : u ∈ S a.1) (hv' : v ∈ S a.1)
    (hs : s ∈ S (!a.1)) (hcs : φ s = 0) :
    φ (u * s * v * factorWordValue (q ++ p)) = 0 := by
  obtain ⟨k, l, x, hk, hl, hck, hcl, hx, he⟩ :=
    bool_cyclic_cut_segment S φ p q a hv hz hc hlen
  rw [he]
  simpa only [mul_assoc] using free_centered_segment_insertion S φ hf hφ
    (show a.1 ≠ !a.1 by cases a.1 <;> decide) hu hv' hs hk hl hcs hck hcl hx

end CStarAbsorption
