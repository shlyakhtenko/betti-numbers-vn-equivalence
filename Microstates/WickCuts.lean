import Microstates.WickWords

namespace Microstates.WickCuts
open CutJet CutCovariance WickChain WickWords
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ} {B : Set A} {s : ℕ → A}
    {i j k t : Option ℕ} {l m N n : ℕ} {x y : A}

theorem letter (one : 1 ∈ B) (a : Letter τ B s i l x) (n : ℕ) (y : A)
    (h : i ≠ some n ∨ ∀ r < l, τ (y * wick (s n) r) = 0) :
    ∃ d, Jet B s (scalar τ) x d ∧ ∀ b, d n y b = 0 := by
  cases a with
  | base b _ => exact ⟨_, .base b, fun _ => rfl⟩
  | noise j r =>
    obtain ⟨d,hd,e⟩ := polynomial one τ s j (r+1)
    refine ⟨d,hd,fun b => e n y b ?_⟩
    by_cases eq : n = j
    · subst j
      exact Or.inr (h.resolve_left (by simp))
    · exact Or.inl eq

theorem cancel (one : 1 ∈ B) (h : Vanish τ B s N) (w : Word τ B s i j l x)
    (p : Word τ B s k t m y) (ne : t ≠ i) (lt : m + l ≤ N) (n : ℕ) :
    ∃ d, Jet B s (scalar τ) x d ∧ ∀ b, d n y b = 0 := by
  induction w generalizing k t m y with
  | @single i l x a =>
    apply letter one a
    by_cases eq : i = some n
    · subst i
      exact Or.inr fun r hr => shorter h p ne r (by omega)
    · exact Or.inl eq
  | @cons i j k l m x z a ij tail ih =>
    have step : i ≠ some n ∨ ∀ r < l, τ (y * wick (s n) r) = 0 := by
      by_cases eq : i = some n
      · subst i
        exact Or.inr fun r hr => shorter h p ne r (by omega)
      · exact Or.inl eq
    obtain ⟨d,hd,ed⟩ := letter one a n y step
    obtain ⟨e,he,ee⟩ := ih (append p ne a) ij (by omega)
    exact ⟨_, .mul hd he, fun b => by simp [prod, ed, ee]⟩

theorem start (one : 1 ∈ B) (h : Vanish τ B s N) (w : Word τ B s i j l x)
    (ne : i ≠ some n) (r : ℕ) (lt : r + l ≤ N) :
    ∃ d, Jet B s (scalar τ) x d ∧ ∀ b, d n (wick (s n) r) b = 0 := by
  cases w with
  | single a => exact letter one a _ _ (.inl ne)
  | cons a ij tail =>
    obtain ⟨d,hd,ed⟩ := letter one a n (wick (s n) r) (.inl ne)
    have aux {y : A} {i l} (a : Letter τ B s i l y) (ne : i ≠ some n) :
        ∃ k, Word τ B s k i (r+l) (wick (s n) r * y) := by
      cases r with
      | zero => exact ⟨i, by simpa [wick] using Word.single a⟩
      | succ r => exact ⟨_, .cons (.noise n r) ne.symm (.single a)⟩
    obtain ⟨k,p⟩ := aux a ne
    obtain ⟨e,he,ee⟩ := cancel one h tail p ij (by omega) n
    exact ⟨_, .mul hd he, fun b => by simp [prod, ed, ee]⟩

end
end Microstates.WickCuts
