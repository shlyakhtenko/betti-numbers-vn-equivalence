import Microstates.ChaosParseval

namespace Microstates.ChaosTruncate
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosInterval ChaosParseval
variable {n : ℕ} {t u : ℝ} [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)

include ht hs

theorem truncate (hu : 0 ≤ u) (hx : Word S t n x) :
    ∃ y ∈ layer S u n, ∀ z ∈ W u, τ (star z * x) = τ (star z * y) := by
  cases hx with
  | scalar => exact ⟨1, Submodule.subset_span (.scalar u), fun _ _ => rfl⟩
  | @node a b t n m x y i ha hab hbt hx hy =>
    rcases le_total b u with hbu|hub
    · exact ⟨_,Submodule.subset_span (Word.node i ha hab hbu hx hy),fun _ _ => rfl⟩
    rcases le_total u a with hua|hau
    · refine ⟨0,zero_mem _,fun z hz => ?_⟩
      rw [center ht hs ha hab (adapted hs hx) (adapted hs hy) (hs.mono hua hz),mul_zero,map_zero]
    refine ⟨_,Submodule.subset_span (Word.node i ha hau le_rfl hx hy),fun z hz => ?_⟩
    rw [cut S a u b, mul_add, map_add, center ht hs hu hub (hs.mono hau (adapted hs hx))
      (hs.mono hau (adapted hs hy)) hz, add_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))

omit ht in
theorem adaptedLayer (hx : x ∈ layer S u n) : x ∈ W u := by
  have e : layer S u n ≤ (W u).toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr fun _ hw => adapted hs hw
  exact e hx

include hJ in
theorem stable (hu : 0 ≤ u) (hut : u ≤ t) (hx : x ∈ W u) (n : ℕ) :
    proj J (layer S t n) (J x) = proj J (layer S u n) (J x) := by
  let P := proj J (layer S u n) (J x)
  have hp : P ∈ ((layer S u n).map J).topologicalClosure :=
    Submodule.starProjection_apply_mem _ _
  apply characterize J
  · have h : layer S u n ≤ layer S t n :=
      Submodule.span_le.mpr fun _ hw => Submodule.subset_span (later hw hut)
    exact Submodule.topologicalClosure_mono (Submodule.map_mono h) hp
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,hy,e⟩ := truncate ht hs hu hz
    have eq (w : A) (hw : w ∈ W u) : inner ℂ (J w) (J z) = inner ℂ (J w) (J y) := by
      rw [hJ,hJ,e w hw]
    have ep : inner ℂ P (J z) = inner ℂ P (J y) := by
      refine closure_minimal (s := ((layer S u n).map J : Set H))
        (t := {v | inner ℂ v (J z) = inner ℂ v (J y)}) ?_
        (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) hp
      rintro _ ⟨w,hw,rfl⟩
      exact eq w (adaptedLayer hs hw)
    change inner ℂ (J x - P) (J z) = 0
    rw [inner_sub_left,eq x hx,ep,← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.le_topologicalClosure _ ⟨_,hy,rfl⟩)
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [inner_add_right,h1,h2]
  | smul _ _ _ h => simp [inner_smul_right,h]

end
end Microstates.ChaosTruncate
