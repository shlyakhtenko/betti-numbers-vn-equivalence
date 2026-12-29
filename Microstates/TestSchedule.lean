import Microstates.Intertwining

/-! The finite test schedule in Lemma 5.3. P indexes the identifications
of the stages with the target, R the allowed connecting maps. -/
namespace Microstates.TestSchedule
open Filter
open scoped Topology
noncomputable section
variable {X P R : ℕ → Type*} {M : Type*} [MetricSpace M]

def radius (n : ℕ) : ℝ := (1/2 : ℝ)^n
theorem positive (n : ℕ) : 0 < radius n := by unfold radius; positivity

abbrev FiniteTests (Y : Type*) := {s : Set Y // s.Finite}

theorem choose_tests (π : ∀ n, P n → X n → M)
    (f : ∀ n, R n → X n → X (n+1))
    (allowed : ∀ n, P n → R n → P (n+1) → Prop)
    (generators : ∀ n, FiniteTests (X n)) (b : ℕ → M)
    (init : P 0)
    (dense : ∀ n p, DenseRange (π n p))
    (step : ∀ n p (E : FiniteTests (X n)), ∃ (r : R n) (q : P (n+1)),
      allowed n p r q ∧ ∀ x ∈ E.val, dist (π n p x) (π (n+1) q (f n r x)) ≤ radius n) :
    ∃ (p : ∀ n, P n) (r : ∀ n, R n) (E : ∀ n, FiniteTests (X n)),
      p 0 = init ∧ ∀ n, allowed n (p n) (r n) (p (n+1)) ∧
        (generators n).val ⊆ (E n).val ∧
        (∀ j ≤ n, ∃ x ∈ (E n).val, dist (b j) (π n (p n) x) ≤ radius n) ∧
        (∀ x ∈ (E n).val, f n (r n) x ∈ (E (n+1)).val) ∧
        ∀ x ∈ (E n).val, dist (π n (p n) x) (π (n+1) (p (n+1)) (f n (r n) x)) ≤ radius n := by
  have near (n : ℕ) (p : P n) (j : ℕ) :
      ∃ x, dist (b j) (π n p x) ≤ radius n := by
    obtain ⟨x,hx⟩ := (dense n p).exists_dist_lt (b j) (positive n)
    exact ⟨x,hx.le⟩
  choose z hz using near
  let enlarge (n : ℕ) (p : P n) (s : FiniteTests (X n)) : FiniteTests (X n) :=
    ⟨s.val ∪ (generators n).val ∪ z n p '' Set.Iic n,
      (s.property.union (generators n).property).union ((Set.finite_Iic n).image _)⟩
  choose ρ q h using step
  let advance (n : ℕ) (a : P n × FiniteTests (X n)) : P (n+1) × FiniteTests (X (n+1)) :=
    let E := enlarge n a.1 a.2
    (q n a.1 E, ⟨f n (ρ n a.1 E) '' E.val, E.property.image _⟩)
  let seq : ∀ n, P n × FiniteTests (X n) :=
    Nat.rec (motive := fun n => P n × FiniteTests (X n)) (init,⟨∅,Set.finite_empty⟩) advance
  let E (n : ℕ) := enlarge n (seq n).1 (seq n).2
  refine ⟨fun n => (seq n).1,fun n => ρ n (seq n).1 (E n),E,rfl,fun n =>
    ⟨(h n (seq n).1 (E n)).1,?_,?_,?_,(h n (seq n).1 (E n)).2⟩⟩
  · exact fun _ hx => Or.inl (Or.inr hx)
  · exact fun j hj => ⟨z n (seq n).1 j,Or.inr ⟨j,hj,rfl⟩,hz n _ j⟩
  · exact fun x hx => Or.inl (Or.inl ⟨x,hx,rfl⟩)

end
end Microstates.TestSchedule
