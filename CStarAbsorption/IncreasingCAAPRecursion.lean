import CStarAbsorption.IncreasingCAAPStep

/-! Dependent recursion of actual isomorphisms along an increasing CAAP chain. -/
namespace CStarAbsorption
open Filter
variable {B : Type*} [CStarAlgebra B]

/-- A stage maps the fixed source onto its actual current chain level. -/
structure IncreasingCAAPStage (τ : B → ℂ) (A N Q E : StarSubalgebra ℂ B) where
  map : A ≃⋆ₐ[ℂ] N
  unitary : N
  control : Set A
  control_finite : control.Finite
  trace : ∀ x, τ (map x) = τ x
  fixed : ∀ x : A, (x : B) ∈ Q → (map x : B) = x
  isUnitary : unitary ∈ _root_.unitary N
  implemented : ∀ x : A, (x : B) ∈ E →
    (map x : B) = (unitary : B) * x * star (unitary : B)

def initialIncreasingCAAPStage (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B)
    (F : Set A) (hF : F.Finite) : IncreasingCAAPStage τ A A Q E where
  map := StarAlgEquiv.refl
  unitary := 1
  control := F
  control_finite := hF
  trace _ := rfl
  fixed _ _ := rfl
  isUnitary := (unitary A).one_mem
  implemented _ _ := by simp

def IncreasingCAAPTransition {τ : B → ℂ} {A L N Q E : StarSubalgebra ℂ B}
    (s : IncreasingCAAPStage τ A L Q E) (t : IncreasingCAAPStage τ A N Q E)
    (a : A) (H : Set B) (d k : ℝ) : Prop :=
  s.control ⊆ t.control ∧ a ∈ t.control ∧
  (∀ x ∈ insert a s.control, ‖(t.map x : B) - (s.map x : B)‖ < d) ∧
  ‖(t.unitary : B) - (s.unitary : B)‖ < d + k ∧
  ‖(t.unitary : B) - 1‖ < ‖(s.unitary : B) - 1‖ + k ∧
  ∀ z ∈ H, ∃ x ∈ t.control, (t.map x : B) = z

theorem increasingCAAPStage_successor [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A L N Q E : StarSubalgebra ℂ B)
    [IsClosed (L : Set B)] [IsClosed (N : Set B)]
    (hAL : A ≤ L) (hLN : L ≤ N)
    (h : RelativeNormCAAPWithImplementation (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype) (E.comap N.subtype))
    (s : IncreasingCAAPStage τ A L Q E) (a : A)
    (H : Set B) (hH : H.Finite) (hHN : H ⊆ N)
    (d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    ∃ t : IncreasingCAAPStage τ A N Q E, IncreasingCAAPTransition s t a H d k :=
  match increasingCAAP_successor τ hτ A L N Q E hAL hLN h s.map s.unitary
    s.isUnitary s.trace s.fixed s.implemented (insert a s.control)
    (s.control_finite.insert a) d k hd hk with
  | ⟨χ, W, ht, hf, hm, hu, hmove, hbound, hi⟩ =>
    let g := fun x : A => (χ x : B)
    let C := insert a s.control ∪ g ⁻¹' H
    let t : IncreasingCAAPStage τ A N Q E :=
      ⟨χ, W, C, (s.control_finite.insert a).union
        (hH.preimage (Subtype.val_injective.comp χ.injective).injOn), ht, hf, hu, hi⟩
    ⟨t, fun _ hx => Or.inl (Set.mem_insert_of_mem a hx),
      Or.inl (Set.mem_insert a s.control), hm, hmove, hbound,
      fun z hz =>
        let x := χ.symm ⟨z, hHN hz⟩
        let he : g x = z := congrArg Subtype.val (χ.apply_symm_apply ⟨z, hHN hz⟩)
        ⟨x, Or.inr ((congrArg (fun b : B => b ∈ H) he).mpr hz), he⟩⟩

/-- Consecutive CAAP supplies the whole controlled sequence, with no isomorphism assumption. -/
theorem increasingCAAPSequence_exists [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (N : ℕ → StarSubalgebra ℂ B)
    [∀ n, IsClosed (N n : Set B)] (hN : Monotone N) (Q E : StarSubalgebra ℂ B)
    (h : ∀ n, RelativeNormCAAPWithImplementation (fun x : N (n + 1) => τ x)
      ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype)
      (E.comap (N (n + 1)).subtype))
    (F : Set (N 0)) (hF : F.Finite) (a : ℕ → N 0)
    (H : ℕ → Set B) (hH : ∀ n, (H n).Finite) (hHN : ∀ n, H n ⊆ N n)
    (d k : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hk : ∀ n, 0 < k n) :
    ∃ s : (n : ℕ) → IncreasingCAAPStage τ (N 0) (N n) Q E,
      s 0 = initialIncreasingCAAPStage τ (N 0) Q E F hF ∧
      ∀ n, IncreasingCAAPTransition (s n) (s (n + 1)) (a n) (H (n + 1)) (d n) (k n) :=
  let next := fun n (s : IncreasingCAAPStage τ (N 0) (N n) Q E) =>
    increasingCAAPStage_successor τ hτ (N 0) (N n) (N (n + 1)) Q E
      (hN (Nat.zero_le n)) (hN (Nat.le_succ n)) (h n) s (a n)
      (H (n + 1)) (hH (n + 1)) (hHN (n + 1)) (d n) (k n) (hd n) (hk n)
  let s : (n : ℕ) → IncreasingCAAPStage τ (N 0) (N n) Q E :=
    Nat.rec (initialIncreasingCAAPStage τ (N 0) Q E F hF)
      (fun n s => Classical.choose (next n s))
  ⟨s, rfl, fun n => Classical.choose_spec (next n (s n))⟩

/-- Earlier controls persist even though the codomain varies with the stage. -/
theorem increasingCAAPSequence_control_mono {τ : B → ℂ}
    {A Q E : StarSubalgebra ℂ B} {N : ℕ → StarSubalgebra ℂ B}
    (s : (n : ℕ) → IncreasingCAAPStage τ A (N n) Q E)
    (a : ℕ → A) (H : ℕ → Set B) (d k : ℕ → ℝ)
    (hs : ∀ n, IncreasingCAAPTransition (s n) (s (n + 1)) (a n) (H (n + 1)) (d n) (k n)) :
    Monotone (fun n => (s n).control) :=
  monotone_nat_of_le_succ (fun n => (hs n).1)

theorem increasingCAAPSequence_source_control {τ : B → ℂ}
    {A Q E : StarSubalgebra ℂ B} {N : ℕ → StarSubalgebra ℂ B}
    (s : (n : ℕ) → IncreasingCAAPStage τ A (N n) Q E)
    (a : ℕ → A) (H : ℕ → Set B) (d k : ℕ → ℝ)
    (hs : ∀ n, IncreasingCAAPTransition (s n) (s (n + 1)) (a n) (H (n + 1)) (d n) (k n)) :
    ∀ x ∈ Set.range a, ∀ᶠ n in atTop, x ∈ (s n).control :=
  fun _ ⟨j, hj⟩ => hj ▸ eventually_atTop.mpr ⟨j + 1, fun _ hn =>
    increasingCAAPSequence_control_mono s a H d k hs hn (hs j).2.1⟩

theorem increasingCAAPSequence_target_control {τ : B → ℂ}
    {A Q E : StarSubalgebra ℂ B} {N : ℕ → StarSubalgebra ℂ B}
    (s : (n : ℕ) → IncreasingCAAPStage τ A (N n) Q E)
    (a : ℕ → A) (H : ℕ → Set B) (hH : Monotone H) (d k : ℕ → ℝ)
    (hs : ∀ n, IncreasingCAAPTransition (s n) (s (n + 1)) (a n) (H (n + 1)) (d n) (k n)) :
    ∀ z ∈ ⋃ n, H n, ∀ᶠ n in atTop, ∃ x ∈ (s n).control, ((s n).map x : B) = z :=
  fun z hz => match Set.mem_iUnion.mp hz with
  | ⟨j, hj⟩ => eventually_atTop.mpr ⟨j + 1, fun n hn =>
    match n, hn with
    | 0, hn => False.elim (Nat.not_succ_le_zero j hn)
    | m + 1, hn => (hs m).2.2.2.2.2 z
        (hH (Nat.le_trans (Nat.le_succ j) hn) hj)⟩

/-- Accumulated norm-smallness uses only the implementation budget. -/
theorem increasingCAAPSequence_unitary_bound {τ : B → ℂ}
    {A Q E : StarSubalgebra ℂ B} {N : ℕ → StarSubalgebra ℂ B}
    (s : (n : ℕ) → IncreasingCAAPStage τ A (N n) Q E)
    (a : ℕ → A) (H : ℕ → Set B) (d k : ℕ → ℝ)
    (hs : ∀ n, IncreasingCAAPTransition (s n) (s (n + 1)) (a n) (H (n + 1)) (d n) (k n))
    (n : ℕ) :
    ‖((s n).unitary : B) - 1‖ ≤ ‖((s 0).unitary : B) - 1‖ + ∑ j ∈ Finset.range n, k j :=
  Nat.rec (by simp) (fun n ih =>
    (((hs n).2.2.2.2.1.le).trans (add_le_add ih (le_refl (k n)))).trans_eq
      (by rw [Finset.sum_range_succ, add_assoc])) n

end CStarAbsorption
