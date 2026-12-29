import Microstates.WickFree

namespace Microstates.WickSpan
open WickChain WickWords FreeConjugation
noncomputable section
variable {A : Type} [CStarAlgebra A]

def space (x : A) := Submodule.span ℂ (Set.range (wick x))

theorem mem (x : A) (k : ℕ) : wick x k ∈ space x := Submodule.subset_span ⟨k,rfl⟩

theorem left (x : A) {y : A} (hy : y ∈ space x) : x*y ∈ space x := by
  unfold space at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact (space x).add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact (space x).smul_mem c a
  | mem y h =>
    obtain ⟨k,rfl⟩ := h
    cases k with
    | zero => rw [wick, mul_one]; exact mem x 1
    | succ k => rw [recurrence]; exact (space x).add_mem (mem x _) (mem x _)

theorem span {x y : A} (sa : star x = x) (hy : y ∈ StarAlgebra.adjoin ℂ ({x} : Set A)) :
    y ∈ space x := by
  change y ∈ (StarAlgebra.adjoin ℂ ({x} : Set A)).toSubalgebra.toSubmodule at hy
  rw [StarAlgebra.adjoin_eq_span] at hy
  refine (Submodule.span_le.mpr ?_ : _ ≤ space x) hy
  intro z hz
  suffices ∀ w ∈ space x, z*w ∈ space x by simpa using this 1 (mem x 0)
  induction hz using Submonoid.closure_induction with
  | one => simp
  | mem z h =>
    have e : z = x := by
      rcases h with h | h
      · exact h
      · have a : star z = x := h
        simpa [sa] using congrArg star a
    subst z
    exact fun _ h => left x h
  | mul a b _ _ f g =>
    intro w hw
    rw [mul_assoc]
    exact f _ (g _ hw)

def sides (B : StarSubalgebra ℂ A) (s : ℕ → A) : Option ℕ → StarSubalgebra ℂ A
  | none => B
  | some n => StarAlgebra.adjoin ℂ ({s n} : Set A)

def letters (τ : A →ₗ[ℂ] ℂ) (B : StarSubalgebra ℂ A) (s : ℕ → A)
    (i : Option ℕ) : Set A := {x | ∃ k, Letter τ (B : Set A) s i k x}

variable {τ : A →ₗ[ℂ] ℂ} {B : StarSubalgebra ℂ A} {s : ℕ → A}

theorem centeredSpan (u : τ 1 = 1) (sa : ∀ n, star (s n) = s n)
    (hw : ∀ n, Standard τ (s n)) {i : Option ℕ} {y : A}
    (hy : y ∈ sides B s i) (z : τ y = 0) : y ∈ Submodule.span ℂ (letters τ B s i) := by
  cases i with
  | none => exact Submodule.subset_span ⟨1,.base hy z⟩
  | some n =>
    let M := Submodule.span ℂ (letters τ B s (some n))
    have e (x : A) (hx : x ∈ space (s n)) : x - τ x • (1 : A) ∈ M := by
      unfold space at hx
      induction hx using Submodule.span_induction with
      | zero => simp
      | mem a h =>
        obtain ⟨k,rfl⟩ := h
        cases k with
        | zero => simp [wick,u]
        | succ k =>
          rw [hw n k, zero_smul, sub_zero]
          exact Submodule.subset_span ⟨_,.noise n k⟩
      | add _ _ _ _ a b =>
        rw [map_add, add_smul, add_sub_add_comm]
        exact M.add_mem a b
      | smul c _ _ a =>
        rw [map_smul, smul_assoc, ← smul_sub]
        exact M.smul_mem c a
    simpa [z] using e y (span (sa n) hy)

end
end Microstates.WickSpan
