import Microstates.FreeConjugation

namespace Microstates.FreeComparison
open FreeConjugation
noncomputable section
variable {A I : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {τ σ : A →ₗ[ℂ] ℂ} {D : Option I → StarSubalgebra ℂ A}

inductive Chain (τ : A →ₗ[ℂ] ℂ) (D : Option I → StarSubalgebra ℂ A) :
    Option (Option I) → A → Prop where
  | nil : Chain τ D none 1
  | cons {i j x y} : x ∈ D i → τ x = 0 → some i ≠ j → Chain τ D j y →
      Chain τ D (some i) (x*y)

def space (τ : A →ₗ[ℂ] ℂ) (D : Option I → StarSubalgebra ℂ A) :=
  Submodule.span ℂ {x | ∃ i, Chain τ D i x}

theorem fresh (u : τ 1 = 1) {i j x y} (hx : x ∈ D i)
    (ne : some i ≠ j) (h : Chain τ D j y) : x*y ∈ space τ D := by
  have a : x - τ x • (1 : A) ∈ D i := (D i).sub_mem hx ((D i).smul_mem (D i).one_mem _)
  have b : τ (x - τ x • (1 : A)) = 0 := by simp [u]
  have k : (x - τ x • (1 : A)) * y ∈ space τ D :=
    Submodule.subset_span ⟨_,Chain.cons a b ne h⟩
  have l : y ∈ space τ D := Submodule.subset_span ⟨_,h⟩
  simpa only [sub_mul,smul_mul_assoc,one_mul,sub_add_cancel] using
    (space τ D).add_mem k ((space τ D).smul_mem (τ x) l)

theorem left (u : τ 1 = 1) {i x y} (hx : x ∈ D i)
    (hy : y ∈ space τ D) : x*y ∈ space τ D := by
  unfold space at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj⟩ := hy
    cases hj with
    | nil => exact fresh u hx (by simp) .nil
    | @cons j k a b ha ta ne h =>
      by_cases e : i = j
      · subst j
        rw [← mul_assoc]
        exact fresh u (mul_mem hx ha) ne h
      · exact fresh u hx (by simpa using e) (.cons ha ta ne h)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a

theorem span (u : τ 1 = 1) {x : A}
    (h : x ∈ StarAlgebra.adjoin ℂ {a | ∃ i, a ∈ D i}) : x ∈ space τ D := by
  have k : ∀ y ∈ space τ D, x*y ∈ space τ D := by
    have z : x ∈ Algebra.adjoin ℂ {a | ∃ i, a ∈ D i} := by
      apply Algebra.adjoin_mono _ h
      rintro a (ha|ha)
      · exact ha
      change ∃ i, star a ∈ D i at ha
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,by simpa using star_mem hi⟩
    clear h
    induction z using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i,hi⟩ := hx; exact fun _ => left u hi
    | algebraMap c => intro y hy; rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]; exact Submodule.smul_mem _ _ hy
    | add _ _ _ _ a b => intro y hy; rw [add_mul]; exact Submodule.add_mem _ (a y hy) (b y hy)
    | mul _ _ _ _ a b => intro y hy; rw [mul_assoc]; exact a _ (b y hy)
  simpa using k 1 (Submodule.subset_span ⟨_,Chain.nil⟩)

theorem evaluate {B : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (π : A →⋆ₐ[ℂ] B) {φ : B →ₗ[ℂ] ℂ} {E : Option I → StarSubalgebra ℂ B}
    (agree : ∀ i, ∀ x ∈ D i, φ (π x) = τ x)
    (inc : ∀ i, ∀ x ∈ D i, π x ∈ E i)
    {j x} (h : Chain τ D j x) :
    match j with
    | none => x = 1
    | some i => Reduced φ E i (π x) := by
  induction h with
  | nil => rfl
  | @cons i j a b ha za ne _ ih =>
    have z := (agree i a ha).trans za
    change Reduced φ E i (π (a*b))
    rw [map_mul]
    cases j with
    | none =>
      change b = 1 at ih
      rw [ih,map_one,mul_one]
      exact .single (inc i a ha) z
    | some k => exact .cons (inc i a ha) z (fun e => ne (congrArg some e)) ih

theorem compare {B C : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
    (π : A →⋆ₐ[ℂ] B) (ρ : A →⋆ₐ[ℂ] C)
    {φ : B →ₗ[ℂ] ℂ} {ψ : C →ₗ[ℂ] ℂ}
    {E : Option I → StarSubalgebra ℂ B} {F : Option I → StarSubalgebra ℂ C}
    (u : φ 1 = 1) (v : ψ 1 = 1) (hf : Free φ E) (hg : Free ψ F)
    (agree : ∀ i, ∀ x ∈ D i, ψ (ρ x) = φ (π x))
    (inc : ∀ i, ∀ x ∈ D i, π x ∈ E i) (inc' : ∀ i, ∀ x ∈ D i, ρ x ∈ F i)
    {x : A} (h : x ∈ StarAlgebra.adjoin ℂ {a | ∃ i, a ∈ D i}) :
    φ (π x) = ψ (ρ x) := by
  let t := φ.comp π.toLinearMap
  have k := span (τ := t) (by change φ (π 1) = 1; rw [map_one,u]) h
  clear h
  unfold space at k
  induction k using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj⟩ := hx
    have a := evaluate π (φ := φ) (fun _ _ _ => rfl) inc hj
    have b := evaluate ρ (φ := ψ) agree inc' hj
    cases j with
    | none => change x = 1 at a; rw [a,map_one π,map_one ρ,u,v]
    | some i => exact (hf (i := i) a).trans (hg (i := i) b).symm
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul c _ _ a => simp [a]

end
end Microstates.FreeComparison
