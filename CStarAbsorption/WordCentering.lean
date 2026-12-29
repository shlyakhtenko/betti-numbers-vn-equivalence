import CStarAbsorption.FreeMomentUniqueness

/-! # Centering and cyclic reduction of factor words -/
namespace CStarAbsorption

variable {I A : Type*} [Ring A] [Algebra ℂ A]

/-- Product of a word whose letters retain their factor indices. -/
def factorWordValue (w : List (I × A)) : A := (w.map Prod.snd).prod

/-- Factor membership of every indexed letter. -/
def FactorWordValid (S : I → Subalgebra ℂ A) (w : List (I × A)) : Prop :=
  ∀ t ∈ w, t.2 ∈ S t.1

/-- Center letters without changing their factor indices. -/
noncomputable def centerFactorWord (φ : A →ₗ[ℂ] ℂ) (w : List (I × A)) : List (I × A) :=
  w.map (fun t => (t.1, t.2 - φ t.2 • 1))

omit [Algebra ℂ A] in
theorem factorWordValue_append (p q : List (I × A)) :
    factorWordValue (p ++ q) = factorWordValue p * factorWordValue q := by
  simp only [factorWordValue, List.map_append, List.prod_append]

omit [Algebra ℂ A] in
theorem factorWordValue_cons (t : I × A) (q : List (I × A)) :
    factorWordValue (t :: q) = t.2 * factorWordValue q := rfl

theorem factorWordValid_append (S : I → Subalgebra ℂ A) (p q : List (I × A)) :
    FactorWordValid S (p ++ q) ↔ FactorWordValid S p ∧ FactorWordValid S q := by
  simp only [FactorWordValid, List.mem_append, or_imp, forall_and]

theorem centerFactorWord_valid (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    {w : List (I × A)} (hw : FactorWordValid S w) : FactorWordValid S (centerFactorWord φ w) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact center_mem_factor S φ (hw u hu)

theorem factorWord_center_letter (φ L : A →ₗ[ℂ] ℂ)
    (p q : List (I × A)) (i : I) (a : A) :
    L (factorWordValue (p ++ (i, a - φ a • 1) :: q)) =
      L (factorWordValue (p ++ (i, a) :: q)) - φ a • L (factorWordValue (p ++ q)) := by
  simp only [factorWordValue_append, factorWordValue_cons, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, map_sub, map_smul]

theorem factorWord_center_suffix (S : I → Subalgebra ℂ A) (φ L : A →ₗ[ℂ] ℂ)
    (n : ℕ) (hshort : ∀ w, FactorWordValid S w → w.length < n → L (factorWordValue w) = 0)
    (p q : List (I × A)) (hp : FactorWordValid S p) (hq : FactorWordValid S q)
    (hlen : p.length + q.length ≤ n) :
    L (factorWordValue (p ++ centerFactorWord φ q)) = L (factorWordValue (p ++ q)) := by
  induction q generalizing p with
  | nil => rfl
  | cons t q ih =>
    have ht : t.2 ∈ S t.1 := hq t (by simp)
    have hq' : FactorWordValid S q := fun u hu => hq u (List.mem_cons_of_mem t hu)
    have hp' : FactorWordValid S (p ++ [(t.1, t.2 - φ t.2 • 1)]) :=
      (factorWordValid_append S _ _).mpr ⟨hp, by
        simpa [FactorWordValid] using center_mem_factor S φ ht⟩
    have hi := ih (p ++ [(t.1, t.2 - φ t.2 • 1)]) hp' hq' (by
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega)
    have hz := hshort (p ++ q) ((factorWordValid_append S _ _).mpr ⟨hp, hq'⟩) (by
      simp only [List.length_append, List.length_cons] at *
      omega)
    calc
      L (factorWordValue (p ++ centerFactorWord φ (t :: q))) =
          L (factorWordValue (p ++ (t.1, t.2 - φ t.2 • 1) :: q)) := by
        simpa only [List.append_assoc, List.singleton_append] using hi
      _ = L (factorWordValue (p ++ t :: q)) := by
        rw [factorWord_center_letter, hz, smul_zero, sub_zero]

theorem centerFactorWord_length (φ : A →ₗ[ℂ] ℂ) (w : List (I × A)) :
    (centerFactorWord φ w).length = w.length := by simp [centerFactorWord]

theorem centerFactorWord_indices (φ : A →ₗ[ℂ] ℂ) (w : List (I × A)) :
    (centerFactorWord φ w).map Prod.fst = w.map Prod.fst := by
  simp only [centerFactorWord, List.map_map, Function.comp_def]

theorem centerFactorWord_centered (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    (w : List (I × A)) : ∀ t ∈ centerFactorWord φ w, φ t.2 = 0 := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact center_functional_zero φ hφ u.2

theorem factorWord_center_all (S : I → Subalgebra ℂ A) (φ L : A →ₗ[ℂ] ℂ)
    (w : List (I × A)) (hw : FactorWordValid S w)
    (hshort : ∀ v, FactorWordValid S v → v.length < w.length → L (factorWordValue v) = 0) :
    L (factorWordValue (centerFactorWord φ w)) = L (factorWordValue w) := by
  simpa only [List.nil_append] using factorWord_center_suffix S φ L w.length hshort [] w
    (by simp [FactorWordValid]) hw (by simp)

omit [Algebra ℂ A] in
theorem factorWord_merge_adjacent (p q : List (I × A)) (i : I) (a b : A) :
    factorWordValue (p ++ (i, a) :: (i, b) :: q) =
      factorWordValue (p ++ (i, a * b) :: q) := by
  simp only [factorWordValue_append, factorWordValue_cons, mul_assoc]

theorem factorWord_merge_valid (S : I → Subalgebra ℂ A)
    (p q : List (I × A)) (i : I) (a b : A)
    (hw : FactorWordValid S (p ++ (i, a) :: (i, b) :: q)) :
    FactorWordValid S (p ++ (i, a * b) :: q) := by
  simp only [FactorWordValid, List.mem_append, List.mem_cons, or_imp,
    forall_and, forall_eq] at hw ⊢
  exact ⟨hw.1, (S i).mul_mem hw.2.1 hw.2.2.1, hw.2.2.2⟩

theorem factorWord_merge_ends (L : A →ₗ[ℂ] ℂ)
    (hL : ∀ a b, L (a * b) = L (b * a)) (q : List (I × A)) (i : I) (a b : A) :
    L (factorWordValue ((i, a) :: (q ++ [(i, b)]))) =
      L (factorWordValue ((i, b * a) :: q)) := by
  simpa only [factorWordValue_cons, factorWordValue_append, factorWordValue,
    List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc] using
      hL (a * factorWordValue q) b

theorem factorWord_merge_ends_valid (S : I → Subalgebra ℂ A)
    (q : List (I × A)) (i : I) (a b : A)
    (hw : FactorWordValid S ((i, a) :: (q ++ [(i, b)]))) :
    FactorWordValid S ((i, b * a) :: q) := by
  simp only [FactorWordValid, List.mem_cons, List.mem_append,
    or_imp, forall_and, forall_eq] at hw ⊢
  exact ⟨(S i).mul_mem hw.2.2.1 hw.1, hw.2.1⟩

/-- No adjacent letters, including the cyclic endpoint pair, belong to the same factor. -/
def FactorWordCyclic (w : List (I × A)) : Prop :=
  (∀ p q i a b, w ≠ p ++ (i, a) :: (i, b) :: q) ∧
  (∀ q i a b, w ≠ (i, a) :: (q ++ [(i, b)]))

theorem cyclicFunctional_zero_word (S : I → Subalgebra ℂ A) (φ L : A →ₗ[ℂ] ℂ)
    (hφ : φ 1 = 1) (hL : ∀ a b, L (a * b) = L (b * a)) (h1 : L 1 = 0)
    (hfactor : ∀ i a, a ∈ S i → L a = 0)
    (hcycle : ∀ w, FactorWordValid S w → (∀ t ∈ w, φ t.2 = 0) →
      2 ≤ w.length → FactorWordCyclic w → L (factorWordValue w) = 0)
    (w : List (I × A)) (hw : FactorWordValid S w) : L (factorWordValue w) = 0 := by
  classical
  suffices hall : ∀ n w, w.length = n → FactorWordValid S w → L (factorWordValue w) = 0 from
    hall w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn hw
    have hshort : ∀ v, FactorWordValid S v → v.length < w.length →
        L (factorWordValue v) = 0 := fun v hv hl => ih v.length (by omega) v rfl hv
    by_cases hlen : 2 ≤ w.length
    · rw [← factorWord_center_all S φ L w hw hshort]
      have hcvalid := centerFactorWord_valid S φ hw
      by_cases hc : FactorWordCyclic (centerFactorWord φ w)
      · exact hcycle _ hcvalid (centerFactorWord_centered φ hφ w)
          (by simpa only [centerFactorWord_length] using hlen) hc
      · simp only [FactorWordCyclic, not_and_or, not_forall, not_not] at hc
        rcases hc with ⟨p, q, i, a, b, he⟩ | ⟨q, i, a, b, he⟩
        · have hv := factorWord_merge_valid S p q i a b (he ▸ hcvalid)
          have hl := centerFactorWord_length φ w
          rw [he] at hl
          rw [he, factorWord_merge_adjacent]
          exact hshort _ hv (by
            simp only [List.length_append, List.length_cons] at hl ⊢
            omega)
        · have hv := factorWord_merge_ends_valid S q i a b (he ▸ hcvalid)
          have hl := centerFactorWord_length φ w
          rw [he] at hl
          rw [he, factorWord_merge_ends L hL]
          exact hshort _ hv (by
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
            omega)
    · cases w with
      | nil => simpa only [factorWordValue, List.map_nil, List.prod_nil] using h1
      | cons t q =>
        cases q with
        | nil => simpa [factorWordValue] using hfactor t.1 t.2 (hw t (by simp))
        | cons u q => simp only [List.length_cons] at hlen; omega

theorem centeredReducedWord_exists_factorWord (S : I → Subalgebra ℂ A)
    (φ : A →ₗ[ℂ] ℂ) {j : Option I} {x : A} (hx : CenteredReducedWord S φ j x) :
    ∃ w, FactorWordValid S w ∧ factorWordValue w = x := by
  induction hx with
  | nil => exact ⟨[], by simp [FactorWordValid], rfl⟩
  | cons i a ha hc hx hij ih =>
    obtain ⟨w, hw, hv⟩ := ih
    refine ⟨(i, a) :: w, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ha
      · exact hw t ht
    · simp only [factorWordValue_cons, hv]

theorem cyclicFunctional_zero_adjoin (S : I → Subalgebra ℂ A) (φ L : A →ₗ[ℂ] ℂ)
    (hφ : φ 1 = 1) (hL : ∀ a b, L (a * b) = L (b * a)) (h1 : L 1 = 0)
    (hfactor : ∀ i a, a ∈ S i → L a = 0)
    (hcycle : ∀ w, FactorWordValid S w → (∀ t ∈ w, φ t.2 = 0) →
      2 ≤ w.length → FactorWordCyclic w → L (factorWordValue w) = 0)
    {x : A} (hx : x ∈ Algebra.adjoin ℂ {a | ∃ i, a ∈ S i}) : L x = 0 := by
  have hker : reducedWordSpan S φ ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro y ⟨j, hy⟩
    obtain ⟨w, hw, rfl⟩ := centeredReducedWord_exists_factorWord S φ hy
    exact cyclicFunctional_zero_word S φ L hφ hL h1 hfactor hcycle w hw
  exact hker (by rw [reducedWordSpan_eq_adjoin S φ hφ]; exact hx)

end CStarAbsorption
