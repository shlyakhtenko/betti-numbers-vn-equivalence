import Microstates.TimeIncrements
import Microstates.WickOutput

namespace Microstates.TimeRestriction
open TimeIncrements FieldSeries FreeConjugation
open scoped InnerProductSpace
noncomputable section
variable {I : Type} {m : ℕ}

theorem extend [Countable I] (j : I → Fin m) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i < b i) (hd : ∀ i k, i ≠ k → j i ≠ j k ∨ b i ≤ a k ∨ b k ≤ a i) :
    ∃ (f : I → ℕ) (v : ℕ → Space ℕ), Function.Injective f ∧ Orthonormal ℝ v ∧
      ∀ i, v (f i) = normalized (j i) (a i) (b i) := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  by_cases hi : Nonempty I
  · let u (n : ℕ) := normalized (j hi.some) (-(n:ℝ)-1) (-(n:ℝ))
    have hu : Orthonormal ℝ u := by
      refine TimeIncrements.orthonormal _ _ _ (fun i => by linarith) ?_
      intro i k ne
      rcases lt_or_gt_of_ne ne with e|e
      · have h' : (i:ℝ) + 1 ≤ k := by exact_mod_cast e
        exact Or.inr (Or.inr (by linarith))
      have h' : (k:ℝ) + 1 ≤ i := by exact_mod_cast e
      exact Or.inr (Or.inl (by linarith))
    let w (i : I) := normalized (j i) (a i) (b i)
    have hw : Orthonormal ℝ w := TimeIncrements.orthonormal j a b h hd
    have cross (i n) : ⟪w i,u n⟫_ℝ = 0 :=
      TimeIncrements.disjoint (Or.inr (Or.inr ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (ha i))))
    let v (n : ℕ) := if e : n ∈ Set.range f then w e.choose else u n
    have eq (i : I) : v (f i) = w i := by
      have e := Set.mem_range_self (f := f) i
      unfold v
      rw [dif_pos e,hf e.choose_spec]
    refine ⟨f,v,hf,⟨?_,?_⟩,eq⟩
    · intro n
      by_cases e : n ∈ Set.range f
      · obtain ⟨i,rfl⟩ := e
        rw [eq,hw.norm_eq_one]
      unfold v
      rw [dif_neg e,hu.norm_eq_one]
    intro n k ne
    by_cases e : n ∈ Set.range f
    · obtain ⟨i,rfl⟩ := e
      rw [eq]
      by_cases ek : k ∈ Set.range f
      · obtain ⟨l,rfl⟩ := ek
        rw [eq]
        exact hw.inner_eq_zero (fun h => ne (congrArg f h))
      rw [show v k = u k from dif_neg ek]
      exact cross _ _
    rw [show v n = u n from dif_neg e]
    by_cases ek : k ∈ Set.range f
    · obtain ⟨l,rfl⟩ := ek
      rw [eq,real_inner_comm,cross]
    rw [show v k = u k from dif_neg ek]
    exact hu.inner_eq_zero ne
  exact ⟨f,TimeChannels.unit,hf,TimeChannels.orthogonal,fun i => (hi ⟨i⟩).elim⟩

variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}

def sides (B : StarSubalgebra ℂ A) (x : I → A) : Option I → StarSubalgebra ℂ A
  | none => B
  | some i => StarAlgebra.adjoin ℂ ({x i} : Set A)

theorem restrict {B : StarSubalgebra ℂ A} {x : I → A} {y : ℕ → A}
    (f : I → ℕ) (hf : Function.Injective f) (eq : ∀ i, y (f i) = x i)
    (h : Free τ (WickSpan.sides B y)) : Free τ (sides B x) := by
  have he (i : Option I) : sides B x i = WickSpan.sides B y (i.map f) := by
    cases i with
    | none => rfl
    | some i => simp [sides,WickSpan.sides,eq]
  have inj : Function.Injective (Option.map f) := by
    intro i j
    cases i <;> cases j <;> simp [hf.eq_iff]
  intro i z hz
  apply h (i := i.map f)
  induction hz with
  | single hx tx => exact .single (by rwa [← he]) tx
  | cons hx tx ne _ ih => exact .cons (by rwa [← he]) tx (fun e => ne (inj e)) ih

end
end Microstates.TimeRestriction
