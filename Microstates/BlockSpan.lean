import Microstates.WickJoint

namespace Microstates.BlockSpan
open CStarAbsorption FreeConjugation JointCornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A) (s : Set (Option I))

def span := Submodule.span ℂ {x : A | x = 1 ∨ ∃ i, Word τ (fun j => D j) s i x}
def blockAlg := StarAlgebra.adjoin ℂ {x : A | ∃ i ∈ s, x ∈ D i}

local notation "t" => τ.positiveMap
local notation "L" => span τ D s
local notation "W" => Word τ (fun j => D j) s

theorem one : (1 : A) ∈ L := Submodule.subset_span (Or.inl rfl)

theorem word {i x} (h : W i x) : x ∈ L := Submodule.subset_span (Or.inr ⟨i,h⟩)

theorem letter {i x} (hi : i ∈ s) (hx : x ∈ D i) : x ∈ L := by
  have h := word τ D s (Word.single hi
    (show x - t x • (1:A) ∈ D i from sub_mem hx ((D i).smul_mem (D i).one_mem _))
    (by simp [τ.normalized]))
  simpa using (L).add_mem h ((L).smul_mem (t x) (one τ D s))

theorem join {i j x y} (hi : i ∈ s) (hx : x ∈ D i) (ne : i ≠ j) (hy : W j y) :
    x*y ∈ L := by
  have h := word τ D s (Word.cons hi
    (show x - t x • (1:A) ∈ D i from sub_mem hx ((D i).smul_mem (D i).one_mem _))
    (by simp [τ.normalized]) ne hy)
  simpa [sub_mul,smul_mul_assoc] using (L).add_mem h ((L).smul_mem (t x) (word τ D s hy))

theorem left {i x y} (hi : i ∈ s) (hx : x ∈ D i) (hy : y ∈ L) : x*y ∈ L := by
  unfold span at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact (L).add_mem ha hb
  | smul c _ _ ha => rw [mul_smul_comm]; exact (L).smul_mem c ha
  | mem z hz =>
    rcases hz with rfl|⟨j,hj⟩
    · rw [mul_one]; exact letter τ D s hi hx
    by_cases h : i = j
    · subst j
      cases hj with
      | single _ ha _ => exact letter τ D s hi (mul_mem hx ha)
      | cons _ ha _ ne tail => rw [← mul_assoc]; exact join τ D s hi (mul_mem hx ha) ne tail
    exact join τ D s hi hx h hj

theorem normal {x : A} (hx : x ∈ blockAlg D s) : x ∈ L := by
  change x ∈ (StarAlgebra.adjoin ℂ {x : A | ∃ i ∈ s, x ∈ D i}).toSubalgebra.toSubmodule at hx
  rw [StarAlgebra.adjoin_eq_span] at hx
  refine (Submodule.span_le.mpr ?_ : _ ≤ L) hx
  intro z hz
  suffices ∀ w ∈ L, z*w ∈ L by simpa using this 1 (one τ D s)
  induction hz using Submonoid.closure_induction with
  | one => simp
  | mem z h =>
    rcases h with ⟨i,hi,hm⟩|⟨i,hi,hm⟩
    · exact fun _ hw => left τ D s hi hm hw
    have e : star z ∈ D i := hm
    exact fun _ hw => left τ D s hi (by simpa using star_mem e) hw
  | mul a b _ _ ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)

end
end Microstates.BlockSpan
