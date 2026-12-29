import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Star.Subalgebra

/-!
# Adapted unitary conjugation of free increments (Lemma 3.2)

The index `none` denotes the past. Each `some i` denotes the unital
star algebra of a fresh increment. We work with the alternating centered
word definition of free independence. The unitaries may be different for
every increment. No topology is required for this finite-step argument.
-/

namespace Microstates.FreeConjugation

noncomputable section
variable {A ι : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A) (u : ι → unitary A)

/-- Nonempty alternating words in centered letters, indexed by first color. -/
inductive Reduced : Option ι → A → Prop where
  | single {i x} : x ∈ D i → τ x = 0 → Reduced i x
  | cons {i j x y} : x ∈ D i → τ x = 0 → i ≠ j → Reduced j y → Reduced i (x * y)

/-- Freeness of the past and all the increment algebras. -/
def Free : Prop := ∀ ⦃i x⦄, Reduced τ D i x → τ x = 0

def rotate : Option ι → A ≃⋆ₐ[ℂ] A
  | none => StarAlgEquiv.refl
  | some i => (Unitary.conjStarAlgAut ℂ A (u i)).symm

omit [StarModule ℂ A] in
@[simp] theorem rotate_none (x : A) : rotate u none x = x := rfl

omit [StarModule ℂ A] in
@[simp] theorem rotate_some (i : ι) (x : A) :
    rotate u (some i) x = star (u i : A) * x * (u i : A) := rfl

def rotated : Option ι → StarSubalgebra ℂ A
  | none => D none
  | some i => (D (some i)).map (rotate u (some i))

theorem mem_rotated {i : Option ι} {y : A} :
    y ∈ rotated D u i ↔ ∃ x ∈ D i, rotate u i x = y := by
  cases i with
  | none => simp [rotated]
  | some i => exact StarSubalgebra.mem_map

variable {τ D u}

omit [StarModule ℂ A] in
theorem trace_rotate (ht : ∀ x y, τ (x * y) = τ (y * x)) (u : ι → unitary A)
    (i : Option ι) (x : A) : τ (rotate u i x) = τ x := by
  cases i with
  | none => rfl
  | some i =>
    rw [rotate_some, ht, ← mul_assoc, (Unitary.mem_iff.mp (u i).property).2, one_mul]

private def tail (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (i : Option ι) : Submodule ℂ A :=
  Submodule.span ℂ {y | Reduced τ D i y}

private theorem start {i x} (hx : x ∈ D i) (tx : τ x = 0) : x ∈ tail τ D i :=
  Submodule.subset_span (Reduced.single hx tx)

private theorem prepend {i j x y} (hx : x ∈ D i) (tx : τ x = 0)
    (hne : i ≠ j) (hy : y ∈ tail τ D j) : x * y ∈ tail τ D i := by
  unfold tail at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Reduced.cons hx tx hne hz)
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

private theorem zero_tail (hf : Free τ D) {i y} (hy : y ∈ tail τ D i) : τ y = 0 := by
  have h : tail τ D i ≤ LinearMap.ker τ := Submodule.span_le.mpr fun _ hx => hf hx
  exact h hy

private theorem center_mem {b : A} {B : StarSubalgebra ℂ A} (hb : b ∈ B) (τ : A →ₗ[ℂ] ℂ) :
    b - τ b • (1 : A) ∈ B := sub_mem hb (B.smul_mem B.one_mem _)

omit [StarRing A] [StarModule ℂ A] in
private theorem center_zero (h1 : τ 1 = 1) (b : A) :
    τ (b - τ b • (1 : A)) = 0 := by simp [h1]

/-- The rightmost past coefficient may be arbitrary. -/
private theorem finish (h1 : τ 1 = 1) {i : ι} {a b : A}
    (ha : a ∈ D (some i)) (ta : τ a = 0) (hb : b ∈ D none) :
    a * b ∈ tail τ D (some i) := by
  have h := prepend ha ta (by simp : some i ≠ none)
    (start (center_mem hb τ) (center_zero h1 b))
  have hs := (tail τ D (some i)).smul_mem (τ b) (start ha ta)
  simpa only [mul_sub, mul_smul_comm, mul_one, sub_add_cancel] using add_mem h hs

/-- For repeated colors the intervening past coefficient must be centered.
For distinct colors its scalar part can simply be removed. -/
private theorem insert_past (h1 : τ 1 = 1) {i j : ι} {a b z : A}
    (ha : a ∈ D (some i)) (ta : τ a = 0) (hb : b ∈ D none)
    (hc : i = j → τ b = 0) (hz : z ∈ tail τ D (some j)) :
    a * (b * z) ∈ tail τ D (some i) := by
  by_cases he : i = j
  · exact prepend ha ta (by simp) (prepend hb (hc he) (by simp) hz)
  have h := prepend ha ta (by simp : some i ≠ none)
    (prepend (center_mem hb τ) (center_zero h1 b) (by simp) hz)
  have hs := (tail τ D (some i)).smul_mem (τ b) (prepend ha ta (by simpa using he) hz)
  simpa only [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, sub_add_cancel]
    using add_mem h hs

private theorem zero_with_past (h1 : τ 1 = 1) (hf : Free τ D)
    {i : ι} {b z : A} (hb : b ∈ D none) (hz : z ∈ tail τ D (some i)) :
    τ (b * z) = 0 := by
  have h := zero_tail hf (prepend (center_mem hb τ) (center_zero h1 b) (by simp) hz)
  simpa [sub_mul, smul_mul_assoc, zero_tail hf hz] using h

/-- Keep the first past letter separate, if present. This retains the
centering needed when the two neighboring increments have the same color. -/
private def Heading (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (u : ι → unitary A) : Option ι → A → Prop
  | some i, y => ∃ z ∈ tail τ D (some i), y = star (u i : A) * z
  | none, y => ∃ b ∈ D none, τ b = 0 ∧
      (y = b ∨ ∃ j z, z ∈ tail τ D (some j) ∧ y = b * (star (u j : A) * z))

private theorem heading (h1 : τ 1 = 1) (ht : ∀ x y, τ (x * y) = τ (y * x))
    (hu : ∀ i, (u i : A) ∈ D none)
    {i y} (hy : Reduced τ (rotated D u) i y) : Heading τ D u i y := by
  induction hy with
  | @single i x hx tx =>
    cases i with
    | none => exact ⟨x, hx, tx, Or.inl rfl⟩
    | some i =>
      obtain ⟨a, ha, rfl⟩ := (mem_rotated D u).mp hx
      rw [trace_rotate ht] at tx
      exact ⟨_, finish h1 ha tx (hu i), mul_assoc _ _ _⟩
  | @cons i j x y hx tx hij _ ih =>
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        obtain ⟨z, hz, rfl⟩ := ih
        exact ⟨x, hx, tx, Or.inr ⟨j, z, hz, rfl⟩⟩
    | some i =>
      obtain ⟨a, ha, rfl⟩ := (mem_rotated D u).mp hx
      rw [trace_rotate ht] at tx
      cases j with
      | some j =>
        obtain ⟨z, hz, rfl⟩ := ih
        refine ⟨_, insert_past h1 ha tx (mul_mem (hu i) (star_mem (hu j)))
          (fun h => (hij (congrArg some h)).elim) hz, ?_⟩
        simp only [rotate_some, mul_assoc]
      | none =>
        obtain ⟨b, hb, tb, rfl | ⟨j, z, hz, rfl⟩⟩ := ih
        · refine ⟨_, finish h1 ha tx (mul_mem (hu i) hb), ?_⟩
          simp only [rotate_some, mul_assoc]
        · have hc : i = j → τ ((u i : A) * b * star (u j : A)) = 0 := by
            rintro rfl
            rw [ht, ← mul_assoc, (Unitary.mem_iff.mp (u i).property).1, one_mul, tb]
          refine ⟨_, insert_past h1 ha tx (mul_mem (mul_mem (hu i) hb) (star_mem (hu j)))
            hc hz, ?_⟩
          simp only [rotate_some, mul_assoc]

/-- Arbitrary unitaries from the past preserve free independence. -/
theorem free_rotated (h1 : τ 1 = 1) (ht : ∀ x y, τ (x * y) = τ (y * x))
    (hf : Free τ D) (hu : ∀ i, (u i : A) ∈ D none) : Free τ (rotated D u) := by
  intro i y hy
  have h := heading h1 ht hu hy
  cases i with
  | some i =>
    obtain ⟨z, hz, rfl⟩ := h
    exact zero_with_past h1 hf (star_mem (hu i)) hz
  | none =>
    obtain ⟨b, hb, tb, rfl | ⟨j, z, hz, rfl⟩⟩ := h
    · exact tb
    rw [← mul_assoc]
    exact zero_with_past h1 hf (mul_mem hb (star_mem (hu j))) hz

/- To recover arbitrary joint moments, expand the original and conjugated
words simultaneously. The outer option encodes the empty word. -/
private inductive Chain (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (u : ι → unitary A) : Option (Option ι) → A → A → Prop where
  | nil : Chain τ D u none 1 1
  | cons {i j x y z} : x ∈ D i → τ x = 0 → some i ≠ j → Chain τ D u j y z →
      Chain τ D u (some i) (x * y) (rotate u i x * z)

private theorem chain_reduced (ht : ∀ x y, τ (x * y) = τ (y * x))
    {k y z} (h : Chain τ D u k y z) :
    match k with
    | none => y = 1 ∧ z = 1
    | some i => Reduced τ D i y ∧ Reduced τ (rotated D u) i z := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons i j x y z hx tx hij _ ih =>
    have hx' := (mem_rotated D u (i := i) (y := rotate u i x)).mpr ⟨x, hx, rfl⟩
    have tx' := (trace_rotate ht u i x).trans tx
    cases j with
    | none =>
      obtain ⟨rfl, rfl⟩ := ih
      simp only [mul_one]
      exact ⟨.single hx tx, .single hx' tx'⟩
    | some j =>
      have hne : i ≠ j := fun he => hij (congrArg some he)
      exact ⟨.cons hx tx hne ih.1, .cons hx' tx' hne ih.2⟩

private inductive Expansion (τ : A →ₗ[ℂ] ℂ) (D : Option ι → StarSubalgebra ℂ A)
    (u : ι → unitary A) : A → A → Prop where
  | basic {k y z} : Chain τ D u k y z → Expansion τ D u y z
  | add {x y z w} : Expansion τ D u x y → Expansion τ D u z w → Expansion τ D u (x + z) (y + w)
  | smul (c : ℂ) {x y} : Expansion τ D u x y → Expansion τ D u (c • x) (c • y)

private theorem expand_fresh (h1 : τ 1 = 1) {i j x y z} (hx : x ∈ D i)
    (hne : some i ≠ j) (h : Chain τ D u j y z) : Expansion τ D u (x * y) (rotate u i x * z) := by
  have hc := Chain.cons (center_mem hx τ) (center_zero h1 x) hne h
  simpa only [map_sub, map_smul, map_one, sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
    using Expansion.add (.basic hc) (.smul (τ x) (.basic h))

private theorem expand_left (h1 : τ 1 = 1) {i x y z} (hx : x ∈ D i)
    (h : Expansion τ D u y z) : Expansion τ D u (x * y) (rotate u i x * z) := by
  induction h with
  | basic h =>
    cases h with
    | nil => exact expand_fresh h1 hx (by simp) .nil
    | @cons j k a b c ha ta hjk hbc =>
      by_cases he : i = j
      · subst j
        rw [← mul_assoc, ← mul_assoc, ← map_mul]
        exact expand_fresh h1 (mul_mem hx ha) hjk hbc
      · exact expand_fresh h1 hx (by simpa using he) (.cons ha ta hjk hbc)
  | add _ _ h h' => rw [mul_add, mul_add]; exact .add h h'
  | smul c _ h => rw [mul_smul_comm, mul_smul_comm]; exact .smul c h

private theorem expansion_trace (ht : ∀ x y, τ (x * y) = τ (y * x))
    (hf : Free τ D) (hf' : Free τ (rotated D u)) {x y} (h : Expansion τ D u x y) :
    τ y = τ x := by
  induction h with
  | @basic k y z h =>
    have hj := chain_reduced ht h
    cases k with
    | none => rw [hj.1, hj.2]
    | some i => exact (hf' hj.2).trans (hf hj.1).symm
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | smul c _ h => rw [map_smul, map_smul, h]

/-- Equality of all joint moments, including arbitrary past coefficients.
Letters can already be adjoints or polynomials in a single increment. -/
theorem joint_trace (h1 : τ 1 = 1) (ht : ∀ x y, τ (x * y) = τ (y * x))
    (hf : Free τ D) (hu : ∀ i, (u i : A) ∈ D none)
    (w : List (Option ι × A)) (hw : ∀ p ∈ w, p.2 ∈ D p.1) :
    τ (w.map (fun p => rotate u p.1 p.2)).prod = τ (w.map Prod.snd).prod := by
  apply expansion_trace ht hf (free_rotated h1 ht hf hu)
  induction w with
  | nil => exact .basic .nil
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact expand_left h1 (hw p (by simp)) (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))

/-- Evaluate the same polynomial before and after the rotations. -/
inductive Paired (D : Option ι → StarSubalgebra ℂ A) (u : ι → unitary A) : A → A → Prop where
  | letter {i x} : x ∈ D i → Paired D u x (rotate u i x)
  | add {x y z w} : Paired D u x y → Paired D u z w → Paired D u (x+z) (y+w)
  | mul {x y z w} : Paired D u x y → Paired D u z w → Paired D u (x*z) (y*w)
  | smul (c : ℂ) {x y} : Paired D u x y → Paired D u (c • x) (c • y)

theorem Paired.star_pair {x y} (h : Paired D u x y) : Paired D u (star x) (star y) := by
  induction h with
  | letter hx => rw [← map_star]; exact .letter (star_mem hx)
  | add _ _ h k => rw [star_add,star_add]; exact .add h k
  | mul _ _ h k => rw [star_mul,star_mul]; exact .mul k h
  | smul c _ h => rw [star_smul,star_smul]; exact .smul _ h

private theorem paired_expand (h1 : τ 1 = 1) {x y} (h : Paired D u x y) :
    ∀ {a b}, Expansion τ D u a b → Expansion τ D u (x*a) (y*b) := by
  induction h with
  | letter hx => exact fun e => expand_left h1 hx e
  | add _ _ h k => intro a b e; rw [add_mul,add_mul]; exact .add (h e) (k e)
  | mul _ _ h k => intro a b e; rw [mul_assoc,mul_assoc]; exact h (k e)
  | smul c _ h => intro a b e; rw [smul_mul_assoc,smul_mul_assoc]; exact .smul _ (h e)

/-- This also applies to successive rotations where the unitaries need
only belong to the past at the start of their own time interval. -/
theorem Paired.trace_eq (h1 : τ 1 = 1) (ht : ∀ x y, τ (x * y) = τ (y * x))
    (hf : Free τ D) (hf' : Free τ (rotated D u)) {x y} (h : Paired D u x y) :
    τ y = τ x := by
  apply expansion_trace ht hf hf'
  simpa only [mul_one] using paired_expand h1 h (.basic .nil)

end

end Microstates.FreeConjugation
