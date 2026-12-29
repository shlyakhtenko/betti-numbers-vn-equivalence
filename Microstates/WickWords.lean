import Microstates.HigherWick

/-! A letter has positive weight. Wick letters have weight equal to their degree. -/
namespace Microstates.WickWords
open CutJet CutCovariance WickChain
noncomputable section
variable {A : Type} [CStarAlgebra A] (τ : A →ₗ[ℂ] ℂ) (B : Set A) (s : ℕ → A)

inductive Letter : Option ℕ → ℕ → A → Prop
  | base {x} : x ∈ B → τ x = 0 → Letter none 1 x
  | noise (n k : ℕ) : Letter (some n) (k+1) (wick (s n) (k+1))

inductive Word : Option ℕ → Option ℕ → ℕ → A → Prop
  | single {i l x} : Letter τ B s i l x → Word i i l x
  | cons {i j k l m x y} : Letter τ B s i l x → i ≠ j → Word j k m y →
      Word i k (l+m) (x*y)

variable {τ B s} {i j k : Option ℕ} {l m : ℕ} {x y : A}

theorem positive (a : Letter τ B s i l x) : 0 < l := by cases a <;> omega

theorem append (w : Word τ B s i j l x) (ne : j ≠ k) (a : Letter τ B s k m y) :
    Word τ B s i k (l+m) (x*y) := by
  induction w with
  | single b => exact .cons b ne (.single a)
  | cons b h _ ih =>
    rw [mul_assoc, Nat.add_assoc]
    exact .cons b h (ih ne)

def Vanish (τ : A →ₗ[ℂ] ℂ) (B : Set A) (s : ℕ → A) (N : ℕ) : Prop :=
  ∀ ⦃i j l x⦄, Word τ B s i j l x → l < N → τ x = 0

theorem shorter {N n : ℕ} (h : Vanish τ B s N) (w : Word τ B s i j l x)
    (ne : j ≠ some n) (k : ℕ) (lt : l+k < N) : τ (x * wick (s n) k) = 0 := by
  cases k with
  | zero => simpa [wick] using h w lt
  | succ k => exact h (append w ne (.noise n k)) lt

theorem polynomial (one : 1 ∈ B) (τ : A →ₗ[ℂ] ℂ) (s : ℕ → A) (n m : ℕ) :
    ∃ d, Jet B s (scalar τ) (wick (s n) m) d ∧
      ∀ r a b, (r ≠ n ∨ ∀ k < m, τ (a * wick (s n) k) = 0) → d r a b = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨_, .base one, fun _ _ _ _ => rfl⟩
  | one =>
    refine ⟨_, .letter n, ?_⟩
    intro r a b h
    rcases h with ne | z
    · simp [atom, ne]
    · have ha : τ a = 0 := by simpa [wick] using z 0 (by omega)
      simp [atom, scalar, ha]
  | more k ih ig =>
    obtain ⟨d,hd,ed⟩ := ih
    obtain ⟨e,he,ee⟩ := ig
    rw [wick, ← HigherWick.comm]
    refine ⟨_, .sub (.mul he (.letter n)) hd, ?_⟩
    intro r a b h
    have sub (m : ℕ) (le : m ≤ k+2) : r ≠ n ∨ ∀ j < m, τ (a * wick (s n) j) = 0 :=
      h.imp_right fun z j lt => z j (by omega)
    simp only [Pi.sub_apply, prod, ee r a _ (sub _ (by omega)), ed r a _ (sub _ (by omega))]
    rcases h with ne | z
    · simp [atom, ne]
    · simp [atom, scalar, z (k+1) (by omega)]

end
end Microstates.WickWords
