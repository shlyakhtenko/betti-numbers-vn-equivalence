import Microstates.PathCompression

/-! The distinguished summand is free from the compressed algebra of
all remaining letters. The trace may be left unnormalized on the corner. -/
namespace Microstates.PathFreeness
open CornerPath PathCompression
open CStarAbsorption CornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    {τ : FaithfulTracialState A}
local notation "trc" => τ.positiveMap
variable (F : Family τ I) (k : I)

def pair : Bool → Set A
  | false => {x | ∃ a ∈ StarAlgebra.adjoin ℂ (others F k), F.p k*a*F.p k = x}
  | true => F.N k

def words (b : Bool) := Submodule.span ℂ {x | Alternating τ (letters F) b x}

theorem appendPath {i b x y} (h : Path F k i b x)
    (g : Alternating τ (letters F) true y) :
    Alternating τ (letters F) b (x*y) := by
  induction h with
  | last h z => exact .cons (i := false) _ ⟨h.1,_,h.2.1⟩ z (by decide) g
  | old h z _ ih =>
    rw [mul_assoc]; exact .cons (i := false) _ ⟨h.1,_,h.2.1⟩ z (by decide) ih
  | fresh _ h z _ ih =>
    rw [mul_assoc]; exact .cons (i := true) _ ⟨_,h⟩ z (by decide) ih

def loops := Submodule.span ℂ {x | Path F k k false x}

theorem centered (hf : Free τ (letters F)) {x} (hx : x ∈ normal F k k) (hz : trc x = 0) :
    x ∈ loops F k := by
  have goal : x - (trc x / trc (F.p k)) • F.p k ∈ loops F k := by
    unfold normal at hx
    clear hz
    induction hx using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨_,rfl⟩ | ⟨b,h⟩
      · rw [div_self (F.weight k),one_smul,sub_self]; exact zero_mem _
      rw [hf (alternate h),zero_div,zero_smul,sub_zero]
      cases b
      · exact Submodule.subset_span h
      · cases h with | fresh ne _ _ _ => exact (ne rfl).elim
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,add_div,add_smul,add_sub_add_comm]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [map_smul,smul_eq_mul,mul_div_assoc,← smul_smul,← smul_sub]
      exact Submodule.smul_mem _ c ha
  simpa only [hz,zero_div,zero_smul,sub_zero] using goal

theorem prependLoop {x y} (hx : x ∈ loops F k) (hy : y ∈ words F true) :
    x*y ∈ words F false := by
  unfold loops at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    unfold words at hy
    induction hy using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span (appendPath F k ha hb)
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ s t => rw [mul_add]; exact add_mem s t
    | smul c _ _ s => rw [mul_smul_comm]; exact Submodule.smul_mem _ c s
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ s t => rw [add_mul]; exact add_mem s t
  | smul c _ _ s => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c s

theorem prependLetter {x y} (hx : x ∈ F.N k) (hz : trc x = 0) (hy : y ∈ words F false) :
    x*y ∈ words F true := by
  unfold words at hy
  induction hy using Submodule.span_induction with
  | mem b hb =>
    exact Submodule.subset_span
      (Alternating.cons (i := true) (S := letters F) x ⟨k,hx⟩ hz (by decide : true ≠ false) hb)
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ s t => rw [mul_add]; exact add_mem s t
  | smul c _ _ s => rw [mul_smul_comm]; exact Submodule.smul_mem _ c s

theorem free [Fintype I] (one : ∑ i, F.p i = 1) (hf : Free τ (letters F)) :
    Free τ (pair F k) := by
  have reduce {x} (h : x ∈ pair F k false) (z : trc x = 0) : x ∈ loops F k := by
    obtain ⟨a,ha,rfl⟩ := h
    exact centered F k hf (PathCompression.compress F k one ha) z
  intro b x hx
  have bound : words F b ≤ LinearMap.ker τ.positiveMap.toLinearMap :=
    Submodule.span_le.mpr fun _ h => hf h
  apply bound
  clear bound
  induction hx with
  | single i a ha z =>
    cases i
    · have sub : loops F k ≤ words F false :=
        Submodule.span_le.mpr fun _ h => Submodule.subset_span (alternate h)
      exact sub (reduce ha z)
    · exact Submodule.subset_span (Alternating.single (S := letters F) true a ⟨k,ha⟩ z)
  | @cons i j w a ha z ne _ ih =>
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact prependLoop F k (reduce ha z) ih
    · exact prependLetter F k ha z ih
    · exact (ne rfl).elim

end
end Microstates.PathFreeness
