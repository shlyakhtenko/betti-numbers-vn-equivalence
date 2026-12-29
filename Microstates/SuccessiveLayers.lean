import Microstates.WickJoint

namespace Microstates.SuccessiveLayers
open CStarAbsorption FreeConjugation JointCornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (D : ℕ → Option I → StarSubalgebra ℂ A)

def family : Option (ℕ × I) → StarSubalgebra ℂ A
  | none => D 0 none
  | some (k,i) => D k (some i)

def tags (n : ℕ) : Set (Option (ℕ × I)) := {p | ∀ k i, p = some (k,i) → k < n}

local notation "W" => Word τ (fun i => family D i)
local notation "R" => Reduced τ.positiveMap.toLinearMap

inductive Shape (n : ℕ) : Option (ℕ × I) → A → Prop
  | fresh {i x} : R (D n) (some i) x → Shape n (some (n,i)) x
  | past {p x} : W (tags n) p x → Shape n p x
  | mixed {p x y i} : W (tags n) p x → R (D n) (some i) y → Shape n p (x*y)

variable {τ D}
theorem head {n k : ℕ} {i : I} {x : A} (h : Shape τ D n (some (k,i)) x) (e : k = n) :
    R (D n) (some i) x := by
  subst k
  cases h with
  | fresh r => exact r
  | past h => exact (lt_irrefl _ (first h _ _ rfl)).elim
  | mixed h _ => exact (lt_irrefl _ (first h _ _ rfl)).elim

theorem old {n : ℕ} {p : Option (ℕ × I)} {x : A} (h : Shape τ D n p x)
    (hp : p ∈ tags n) (hf : Joint τ (fun i => family D i) (tags n))
    (hm : ∀ i ∈ tags n, family D i ≤ D n none) : R (D n) none x := by
  have mem {q z} (hz : W (tags n) q z) : z ∈ D n none := by
    induction hz with
    | single hi hx _ => exact hm _ hi hx
    | cons hi hx _ _ _ ih => exact mul_mem (hm _ hi hx) ih
  cases h with
  | fresh _ => exact (lt_irrefl _ (hp _ _ rfl)).elim
  | past h => exact .single (mem h) (hf h)
  | mixed h g => exact .cons (mem h) (hf h) (by simp) g

theorem split {n : ℕ} {p : Option (ℕ × I)} (hp : p ∈ tags (n+1)) :
    p ∈ tags n ∨ ∃ i, p = some (n,i) := by
  cases p with
  | none => exact Or.inl (by simp [tags])
  | some p =>
    obtain ⟨k,i⟩ := p
    have e := hp k i rfl
    by_cases h : k = n
    · exact Or.inr ⟨i,by rw [h]⟩
    left
    rintro j l eq
    cases eq
    omega

theorem shape {n : ℕ} {p : Option (ℕ × I)} {x : A}
    (hf : Joint τ (fun i => family D i) (tags n))
    (hm : ∀ i ∈ tags n, family D i ≤ D n none)
    (h : W (tags (n+1)) p x) : Shape τ D n p x := by
  induction h with
  | single hp hx tx =>
    rcases split hp with hp|⟨i,rfl⟩
    · exact .past (.single hp hx tx)
    exact .fresh (.single hx tx)
  | @cons p q x y hp hx tx ne hy ih =>
    rcases split hp with hp|⟨i,rfl⟩
    · cases ih with
      | fresh r => exact .mixed (.single hp hx tx) r
      | past w => exact .past (.cons hp hx tx ne w)
      | mixed w r => rw [← mul_assoc]; exact .mixed (.cons hp hx tx ne w) r
    rcases split (first hy) with hq|⟨j,rfl⟩
    · exact .fresh (.cons hx tx (by simp) (old ih hq hf hm))
    exact .fresh (.cons hx tx (fun e => ne (by rw [Option.some.inj e])) (head ih rfl))

theorem joint (hf : ∀ n, Free τ.positiveMap.toLinearMap (D n))
    (hm : ∀ n i, i ∈ tags n → family D i ≤ D n none) (n : ℕ) :
    Joint τ (fun i => family D i) (tags n) := by
  induction n with
  | zero =>
    have only (p : Option (ℕ × I)) (h : p ∈ tags 0) : p = none := by
      rcases p with _|⟨k,i⟩
      · rfl
      exact (Nat.not_lt_zero k (h k i rfl)).elim
    intro p z hz
    cases hz with
    | single _ _ tx => exact tx
    | cons hi _ _ ne tail => exact (ne ((only _ hi).trans (only _ (first tail)).symm)).elim
  | succ n ih =>
    intro p z hz
    have h := shape ih (hm n) hz
    rcases split (first hz) with hp|⟨i,rfl⟩
    · exact hf _ (old h hp ih (hm n))
    exact hf _ (head h rfl)

theorem free (hf : ∀ n, Free τ.positiveMap.toLinearMap (D n))
    (hm : ∀ n i, i ∈ tags n → family D i ≤ D n none) : Free τ.positiveMap.toLinearMap (family D) := by
  intro p z hz
  suffices ∃ n, ∀ k ≥ n, W (tags k) p z by
    obtain ⟨n,h⟩ := this
    exact joint hf hm n (h n le_rfl)
  have bound (p : Option (ℕ × I)) : ∃ n, ∀ k ≥ n, p ∈ tags k := by
    rcases p with _|⟨j,i⟩
    · exact ⟨0,by simp [tags]⟩
    refine ⟨j+1,?_⟩
    rintro k h l a e
    cases e
    exact h
  induction hz with
  | @single i x hx tx =>
    obtain ⟨n,h⟩ := bound i
    exact ⟨n,fun k hk => .single (h k hk) hx tx⟩
  | @cons i j x y hx tx ne _ ih =>
    obtain ⟨n,h⟩ := bound i
    obtain ⟨m,e⟩ := ih
    exact ⟨max n m,fun k hk => .cons (h k (le_trans (le_max_left _ _) hk))
      hx tx ne (e k (le_trans (le_max_right _ _) hk))⟩

end
end Microstates.SuccessiveLayers
