import CStarAbsorption.FreeCenteredMoments

/-! # Nonempty centered alternating segments with both endpoint factors recorded -/
namespace CStarAbsorption

variable {I A : Type*} [Ring A] [Algebra ℂ A]

inductive CenteredSegment (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) : I → I → A → Prop
  | single (i : I) (a : A) (ha : a ∈ S i) (hc : φ a = 0) : CenteredSegment S φ i i a
  | cons (i : I) (a : A) (ha : a ∈ S i) (hc : φ a = 0)
      {j k : I} {x : A} (hx : CenteredSegment S φ j k x) (hij : i ≠ j) :
      CenteredSegment S φ i k (a * x)

variable (S : I → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)

theorem centeredSegment_reduced {i j : I} {x : A} (hx : CenteredSegment S φ i j x) :
    CenteredReducedWord S φ (some i) x := by
  induction hx with
  | single i a ha hc =>
    simpa only [mul_one] using CenteredReducedWord.cons i a ha hc .nil (by simp)
  | cons i a ha hc hx hij ih =>
    exact CenteredReducedWord.cons i a ha hc ih (by simpa using Ne.symm hij)

theorem centeredSegment_append {i j k : I} {x b : A}
    (hx : CenteredSegment S φ i j x) (hb : b ∈ S k) (hcb : φ b = 0) (hjk : j ≠ k) :
    CenteredSegment S φ i k (x * b) := by
  induction hx with
  | single i a ha hc => exact .cons i a ha hc (.single k b hb hcb) hjk
  | cons i a ha hc hx hij ih =>
    simpa only [mul_assoc] using CenteredSegment.cons i a ha hc (ih hjk) hij

variable (hf : FreeFactorFamily S φ) (hφ : φ 1 = 1)
include hf

theorem centeredSegment_trace_zero {i j : I} {x : A} (hx : CenteredSegment S φ i j x) :
    φ x = 0 := hf i x (centeredSegment_reduced S φ hx)

include hφ

theorem free_prefix_reduced_trace_zero {i j : I} {a x : A}
    (ha : a ∈ S i) (hx : CenteredReducedWord S φ (some j) x) (hij : i ≠ j) :
    φ (a * x) = 0 := by
  have h := hf i _ (CenteredReducedWord.cons i (a - φ a • 1)
    (center_mem_factor S φ ha) (center_functional_zero φ hφ a) hx (by simpa using Ne.symm hij))
  have hz := hf j x hx
  simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, hz, smul_zero, sub_zero] using h

theorem free_prefix_segment_trace_zero {i j k : I} {a x : A}
    (ha : a ∈ S i) (hx : CenteredSegment S φ j k x) (hij : i ≠ j) : φ (a * x) = 0 :=
  free_prefix_reduced_trace_zero S φ hf hφ ha (centeredSegment_reduced S φ hx) hij

theorem free_segment_boundary_trace_zero {i j k : I} {a x b : A}
    (ha : a ∈ S i) (hx : CenteredSegment S φ i j x)
    (hb : b ∈ S k) (hcb : φ b = 0) (hjk : j ≠ k) : φ (a * x * b) = 0 := by
  cases hx with
  | single i u hu hcu =>
    rw [free_factor_pair S φ hf hφ hjk ((S i).mul_mem ha hu) hb, hcb, mul_zero]
  | @cons i u hu hcu j l x hx hij =>
    have h := free_prefix_segment_trace_zero S φ hf hφ ((S i).mul_mem ha hu)
      (centeredSegment_append S φ hx hb hcb hjk) hij
    simpa only [mul_assoc] using h

/-- A possibly noncentered factor between an arbitrary prefix and a nonempty centered
segment contributes zero when the segment has a centered endpoint in the other factor. -/
theorem free_segment_two_prefixes_trace_zero {i j : I} {a t x b : A}
    (hij : i ≠ j) (ha : a ∈ S i) (ht : t ∈ S j)
    (hx : CenteredSegment S φ i i x) (hb : b ∈ S j) (hcb : φ b = 0) :
    φ (a * t * x * b) = 0 := by
  have hs := centeredSegment_append S φ hx hb hcb hij
  have hc := free_prefix_segment_trace_zero S φ hf hφ ha
    (CenteredSegment.cons j (t - φ t • 1) (center_mem_factor S φ ht)
      (center_functional_zero φ hφ t) hs hij.symm) hij
  have hz := free_segment_boundary_trace_zero S φ hf hφ ha hx hb hcb hij
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, map_sub, map_smul, ← mul_assoc, hz, smul_zero, sub_zero] using hc

/-- The arbitrary-length insertion identity used for the derivative of a cyclically
alternating word with at least two coefficient blocks. The unmodified segment is
nonempty and begins and ends in the coefficient factor. -/
theorem free_centered_segment_insertion {i j : I} {a s c k x l : A}
    (hij : i ≠ j) (ha : a ∈ S i) (hc : c ∈ S i)
    (hs : s ∈ S j) (hk : k ∈ S j) (hl : l ∈ S j)
    (hcs : φ s = 0) (hck : φ k = 0) (hcl : φ l = 0)
    (hx : CenteredSegment S φ i i x) : φ (a * s * c * k * x * l) = 0 := by
  have htail := centeredSegment_append S φ hx hl hcl hij
  have hmiddle := CenteredSegment.cons j k hk hck htail hij.symm
  have hcenter := CenteredSegment.cons i (c - φ c • 1)
    (center_mem_factor S φ hc) (center_functional_zero φ hφ c) hmiddle hij
  have hfull := CenteredSegment.cons j s hs hcs hcenter hij.symm
  have h := free_prefix_segment_trace_zero S φ hf hφ ha hfull hij
  have hz := free_segment_two_prefixes_trace_zero S φ hf hφ hij ha
    ((S j).mul_mem hs hk) hx hl hcl
  have hz' : φ (a * s * k * x * l) = 0 := by
    simpa only [← mul_assoc] using hz
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul,
    map_sub, map_smul, ← mul_assoc, hz', smul_zero, sub_zero] using h

end CStarAbsorption
