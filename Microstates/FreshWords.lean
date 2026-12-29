import Microstates.WickSpan

namespace Microstates.FreshWords
open FreeConjugation
noncomputable section
variable {A : Type} [CStarAlgebra A] (τ : A →ₗ[ℂ] ℂ)
    (D : Option ℕ → StarSubalgebra ℂ A)

inductive Word : ℕ → A → Prop
  | single {i x} (hx : x ∈ D (some i)) (z : τ x = 0) : Word i x
  | cons {i j x y} (hx : x ∈ D (some i)) (z : τ x = 0) (ne : i ≠ j)
      (w : Word j y) : Word i (x*y)

def words : Set A := {x | ∃ i, Word τ D i x}
def space := Submodule.span ℂ (insert 1 (words τ D))
def rest := StarAlgebra.adjoin ℂ {x | ∃ i, x ∈ D (some i)}

variable {τ D} {i : ℕ} {x y : A}

theorem reduced (a : Word τ D i x) : Reduced τ D (some i) x := by
  induction a with
  | single h z => exact .single h z
  | cons h z ne _ ih => exact .cons h z (fun e => ne (Option.some.inj e)) ih

theorem append (a : Word τ D i x) (b : Reduced τ D none y) :
    Reduced τ D (some i) (x*y) := by
  induction a with
  | single h z => exact .cons h z (by simp) b
  | cons h z ne _ ih =>
    rw [mul_assoc]; exact .cons h z (fun e => ne (Option.some.inj e)) ih

theorem mem (a : Word τ D i x) : x ∈ space τ D := Submodule.subset_span (.inr ⟨_,a⟩)

theorem unit (τ : A →ₗ[ℂ] ℂ) (D : Option ℕ → StarSubalgebra ℂ A) :
    (1:A) ∈ space τ D := Submodule.subset_span (.inl rfl)

theorem split (u : τ 1 = 1) (h : x ∈ D (some i)) (m : y ∈ space τ D)
    (k : ∀ a ∈ D (some i), τ a = 0 → a*y ∈ space τ D) : x*y ∈ space τ D := by
  have z := k (x - τ x • (1:A))
    ((D _).sub_mem h ((D _).smul_mem (D _).one_mem _)) (by simp [u])
  rw [sub_mul,smul_mul_assoc,one_mul] at z
  simpa using add_mem z ((space τ D).smul_mem (τ x) m)

theorem start (u : τ 1 = 1) (h : x ∈ D (some i)) : x ∈ space τ D := by
  simpa using split u h (unit τ D) (fun a ha z => by rw [mul_one]; exact mem (.single ha z))

theorem before (u : τ 1 = 1) {j : ℕ} (h : x ∈ D (some i)) (w : Word τ D j y) :
    x*y ∈ space τ D := by
  by_cases e : i = j
  · subst j
    cases w with
    | single a _ => exact start u ((D _).mul_mem h a)
    | cons a _ ne v =>
      rw [← mul_assoc]
      exact split u ((D _).mul_mem h a) (mem v) (fun _ b z => mem (.cons b z ne v))
  · exact split u h (mem w) (fun _ a z => mem (.cons a z e w))

theorem left (u : τ 1 = 1) (h : x ∈ D (some i)) (m : y ∈ space τ D) :
    x*y ∈ space τ D := by
  unfold space at m
  induction m using Submodule.span_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨j,w⟩
    · rw [mul_one]; exact start u h
    · exact before u h w
  | zero => simp
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul c _ _ k => rw [mul_smul_comm]; exact (space τ D).smul_mem c k

theorem normal (u : τ 1 = 1) (h : x ∈ rest D) : x ∈ space τ D := by
  change x ∈ (StarAlgebra.adjoin ℂ {y | ∃ i, y ∈ D (some i)}).toSubalgebra.toSubmodule at h
  rw [StarAlgebra.adjoin_eq_span] at h
  refine (Submodule.span_le.mpr ?_ : _ ≤ space τ D) h
  intro z hz
  suffices ∀ w ∈ space τ D, z*w ∈ space τ D by simpa using this 1 (unit τ D)
  induction hz using Submonoid.closure_induction with
  | one => simp
  | mem z h =>
    rcases h with ⟨i,a⟩ | ⟨i,a⟩
    · exact fun _ b => left u a b
    · have k : star z ∈ D (some i) := a
      exact fun _ b => left u (by simpa using (D _).star_mem' k : z ∈ D (some i)) b
  | mul _ _ _ _ f g =>
    intro w hw
    rw [mul_assoc]; exact f _ (g _ hw)

theorem centered (u : τ 1 = 1) (hf : Free τ D) (h : x ∈ rest D) (z : τ x = 0) :
    x ∈ Submodule.span ℂ (words τ D) := by
  have m := normal u h
  suffices x - τ x • (1:A) ∈ Submodule.span ℂ (words τ D) by simpa [z] using this
  clear h z
  unfold space at m
  induction m using Submodule.span_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨i,b⟩
    · simp [u]
    rw [hf (reduced b),zero_smul,sub_zero]
    exact Submodule.subset_span ⟨_,b⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,add_smul,add_sub_add_comm]; exact add_mem a b
  | smul c _ _ k => rw [map_smul,smul_eq_mul,← smul_smul,← smul_sub]; exact Submodule.smul_mem _ c k

end
end Microstates.FreshWords
