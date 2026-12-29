import CStarAbsorption.ApproximationStep

/-! # Recursive protected approximation from norm-CAAP -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

/-- Data and invariants retained at every stage of the construction. -/
structure ApproximationStage (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B) where
  map : B ≃⋆ₐ[ℂ] B
  unitary : B
  control : Set B
  control_finite : control.Finite
  control_subset : control ⊆ A
  trace : ∀ b, τ (map b) = τ b
  fixed : Set.EqOn map id Q
  unitary_left : star unitary * unitary = 1
  unitary_right : unitary * star unitary = 1
  implemented : Set.EqOn map (fun b => unitary * b * star unitary) E

def initialApproximationStage (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A) : ApproximationStage τ A Q E where
  map := StarAlgEquiv.refl
  unitary := 1
  control := F
  control_finite := hF
  control_subset := hFA
  trace _ := rfl
  fixed _ _ := rfl
  unitary_left := by simp
  unitary_right := by simp
  implemented _ _ := by simp

/-- A transition retains every earlier control and adds a new range witness. -/
def ApproximationTransition {τ : B → ℂ} {A Q E : StarSubalgebra ℂ B}
    (s t : ApproximationStage τ A Q E) (a z : B) (d k : ℝ) : Prop :=
  s.control ⊆ t.control ∧ a ∈ t.control ∧
  (∀ b ∈ insert a s.control, ‖t.map b - s.map b‖ < d) ∧
  ‖t.unitary - s.unitary‖ < k ∧
  ∃ y ∈ A, y ∈ t.control ∧ ‖t.map y - z‖ < d

theorem approximationStage_successor (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (h : RelativeNormCAAPWithImplementation τ A Q E)
    (s : ApproximationStage τ A Q E) (a : B) (ha : a ∈ A) (z : B)
    (d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    ∃ t : ApproximationStage τ A Q E, ApproximationTransition s t a z d k := by
  obtain ⟨γ, W, ht, hf, hm, ⟨y, hy, he⟩, hWl, hWr, hW, hi⟩ :=
    relativeNormCAAPWithImplementation_step τ A Q E h s.map s.unitary
      s.unitary_left s.unitary_right s.trace s.fixed s.implemented
      (insert a s.control) (s.control_finite.insert a)
      (Set.insert_subset ha s.control_subset) z d d k hd hd hk
  let t : ApproximationStage τ A Q E :=
    ⟨γ, W, insert y (insert a s.control), (s.control_finite.insert a).insert y,
      Set.insert_subset hy (Set.insert_subset ha s.control_subset), ht, hf, hWl, hWr, hi⟩
  refine ⟨t, ?_, ?_, hm, hW, y, hy, ?_, he⟩
  · intro b hb
    exact Set.mem_insert_of_mem y (Set.mem_insert_of_mem a hb)
  · exact Set.mem_insert_of_mem y (Set.mem_insert a s.control)
  · exact Set.mem_insert y (insert a s.control)

/-- Local CAAP supplies an infinite sequence with all stage invariants. -/
theorem approximationSequence_exists (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (h : RelativeNormCAAPWithImplementation τ A Q E)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A)
    (a z : ℕ → B) (ha : ∀ n, a n ∈ A)
    (d k : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hk : ∀ n, 0 < k n) :
    ∃ s : ℕ → ApproximationStage τ A Q E,
      s 0 = initialApproximationStage τ A Q E F hF hFA ∧
      ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n) := by
  choose next hnext using fun n (s : ApproximationStage τ A Q E) =>
    approximationStage_successor τ A Q E h s (a n) (ha n) (z n) (d n) (k n) (hd n) (hk n)
  let s : ℕ → ApproximationStage τ A Q E :=
    Nat.rec (initialApproximationStage τ A Q E F hF hFA) next
  exact ⟨s, rfl, fun n => hnext n (s n)⟩

/-- Persistent controls turn each earlier range witness into an eventual control. -/
theorem approximationSequence_control_mono {τ : B → ℂ} {A Q E : StarSubalgebra ℂ B}
    (s : ℕ → ApproximationStage τ A Q E) (a z : ℕ → B) (d k : ℕ → ℝ)
    (hs : ∀ n, ApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n)) :
    Monotone (fun n => (s n).control) := by
  exact monotone_nat_of_le_succ (fun n => (hs n).1)

end CStarAbsorption
