import CStarAbsorption.PolynomialWordEstimates

/-! # Formal differentiation by replacing letters in polynomial presentations -/
namespace CStarAbsorption

variable {I : Type*}

noncomputable def formalWordDerivative (Q : I → List (ℂ × List I)) (w : List I) :
    List (ℂ × List I) :=
  (wordCuts w).flatMap (fun t => (Q t.2.1).map
    (fun z => (z.1, t.1 ++ z.2 ++ t.2.2)))

noncomputable def formalPolynomialDerivative (Q : I → List (ℂ × List I))
    (p : List (ℂ × List I)) : List (ℂ × List I) :=
  p.flatMap (fun t => (formalWordDerivative Q t.2).map (fun z => (t.1 * z.1, z.2)))

theorem formalWordDerivative_mem (Q : I → List (ℂ × List I)) (w : List I)
    (t : ℂ × List I) : t ∈ formalWordDerivative Q w ↔
      ∃ u i v c z, w = u ++ i :: v ∧ (c, z) ∈ Q i ∧ t = (c, u ++ z ++ v) := by
  simp only [formalWordDerivative, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨u, i, v⟩, hcut, ⟨⟨c, z⟩, hz, rfl⟩⟩
    exact ⟨u, i, v, c, z, (mem_wordCuts w u i v).mp hcut, hz, rfl⟩
  · rintro ⟨u, i, v, c, z, hw, hz, rfl⟩
    exact ⟨(u, i, v), (mem_wordCuts w u i v).mpr hw, (c, z), hz, rfl⟩

theorem formalWordDerivative_degree (Q : I → List (ℂ × List I)) (w : List I)
    (d : ℕ) (hQ : ∀ i t, t ∈ Q i → t.2.length ≤ d)
    (t : ℂ × List I) (ht : t ∈ formalWordDerivative Q w) :
    t.2.length ≤ w.length + d - 1 := by
  obtain ⟨u, i, v, c, z, rfl, hz, rfl⟩ := (formalWordDerivative_mem Q w t).mp ht
  have h := hQ i (c, z) hz
  simp only [List.length_append, List.length_cons] at *
  omega

theorem formalPolynomialDerivative_degree (Q : I → List (ℂ × List I))
    (p : List (ℂ × List I)) (L d : ℕ)
    (hQ : ∀ i t, t ∈ Q i → t.2.length ≤ d)
    (hp : ∀ t ∈ p, t.2.length ≤ L)
    (t : ℂ × List I) (ht : t ∈ formalPolynomialDerivative Q p) :
    t.2.length ≤ L + d - 1 := by
  simp only [formalPolynomialDerivative, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, z, hz, rfl⟩ := ht
  have h := formalWordDerivative_degree Q a.2 d hQ z hz
  have h' := hp a ha
  dsimp at *
  omega

theorem formalPolynomialDerivative_iterate_degree (Q : I → List (ℂ × List I))
    (p : List (ℂ × List I)) (L e : ℕ)
    (hQ : ∀ i t, t ∈ Q i → t.2.length ≤ e + 1)
    (hp : ∀ t ∈ p, t.2.length ≤ L) (j : ℕ)
    (t : ℂ × List I) (ht : t ∈ (formalPolynomialDerivative Q)^[j] p) :
    t.2.length ≤ L + j * e := by
  induction j generalizing t with
  | zero => simpa using hp t ht
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at ht
    have h := formalPolynomialDerivative_degree Q
      ((formalPolynomialDerivative Q)^[j] p) (L + j * e) (e + 1) hQ
      (fun z hz => ih z hz) t ht
    rw [Nat.succ_mul]
    omega

end CStarAbsorption
