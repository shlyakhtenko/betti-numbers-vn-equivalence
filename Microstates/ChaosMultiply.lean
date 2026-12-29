import Microstates.ChaosContraction

namespace Microstates.ChaosMultiply
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosInterval ChaosParseval
variable {n m : ℕ} {t : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))
    (hn : ∀ x, ‖J x‖ ≤ ‖x‖) [DecidableEq I]
    (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (sa : ∀ t ≥ 0, ∀ i, star (S t i) = S t i)
    (hb : ∀ a b, 0 ≤ a → a ≤ b → ∀ i, ‖S b i - S a i‖ ≤ 2 * Real.sqrt (b-a))

open ChaosDiagonal ChaosContraction

def spanAt (J : A →ₗ[ℂ] H) (S : ℝ → I → A) (t : ℝ) :=
  ((allLayers S t).map J).topologicalClosure.comap J

omit [DecidableEq I] in
theorem inside (hx : Word S t n x) : x ∈ spanAt J S t :=
  Submodule.le_topologicalClosure ((allLayers S t).map J) ⟨_,simple hx,rfl⟩

omit [DecidableEq I] in
theorem extend {u : ℝ}
    (T : H →L[ℂ] H) {f : A →ₗ[ℂ] A} (hf : ∀ z, T (J z) = J (f z))
    (hw : ∀ k z, Word S u k z → f z ∈ spanAt J S t)
    (hx : x ∈ spanAt J S u) : f x ∈ spanAt J S t := by
  change J (f x) ∈ ((allLayers S t).map J).topologicalClosure
  rw [← hf]
  apply closure_minimal (s := ((allLayers S u).map J : Set H))
    (t := T ⁻¹' (((allLayers S t).map J).topologicalClosure : Set H))
    _ ((Submodule.isClosed_topologicalClosure _).preimage T.continuous) hx
  rintro _ ⟨z,hz,rfl⟩
  rw [Set.mem_preimage, hf]
  have h : allLayers S u ≤ (spanAt J S t).comap f :=
    iSup_le fun k => Submodule.span_le.mpr fun w h => hw k w h
  exact h hz

include hJ hn ht hs sa hb in
theorem overlap (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hac : a ≤ c) (hct : c ≤ t)
    (hx : Word S a n x) (hy : Word S a m y) :
    (S c i - S a i) * inc S a b j x y ∈ spanAt J S t := by
  rcases le_total c b with hcb|hbc
  · rw [cut S a c b j, mul_add]
    refine add_mem ?_ ?_
    · simpa only [raw, inc, mul_assoc] using
        (show raw S i j x y a c ∈ spanAt J S t from
          diagonal J hJ hn ht hs sa hb ha hac hct hx hy)
    · simpa only [inc, one_mul, mul_assoc] using inside J
        (Word.node j (ha.trans hac) hcb hbt
          (Word.node i ha hac le_rfl (.scalar a) hx) (later hy hac))
  · rw [show S c i - S a i = (S b i - S a i) + (S c i - S b i) by abel, add_mul]
    refine add_mem ?_ ?_
    · simpa only [raw, inc, mul_assoc] using
        (show raw S i j x y a b ∈ spanAt J S t from
          diagonal J hJ hn ht hs sa hb ha hab hbt hx hy)
    · simpa only [inc, one_mul] using inside J
        (Word.node i (ha.trans hab) hbc hct (.scalar b)
          (Word.node j ha hab le_rfl hx hy))

variable (right : ∀ y, ∃ T : H →L[ℂ] H, ∀ z, T (J z) = J (z*y))
    (zero : ∀ i, S 0 i = 0)

include hJ hn ht hs sa hb right zero in
theorem generator (hx : Word S t n x) (hc : 0 ≤ c) (hct : c ≤ t) :
    S c i * x ∈ spanAt J S t := by
  induction hx generalizing c with
  | scalar =>
    simpa [inc,zero] using inside (S := S) J (Word.node i le_rfl hc hct (.scalar 0) (.scalar 0))
  | @node a b t n m x y j ha hab hbt hx hy ih _ =>
    have early (d : ℝ) (hd : 0 ≤ d) (hda : d ≤ a) :
        S d i * inc S a b j x y ∈ spanAt J S t := by
      let v := (S b j - S a j) * y
      obtain ⟨T,hT⟩ := right v
      have e := extend J (t := t) T (f := LinearMap.mulRight ℂ v) hT
        (fun k z hz => by
          simpa [LinearMap.mulRight_apply,v,inc,mul_assoc] using
            inside J (Word.node j ha hab hbt hz hy)) (ih hd hda)
      simpa [LinearMap.mulRight_apply,v,inc,mul_assoc] using e
    rcases le_total c a with hca|hac
    · exact early c hc hca
    have e := add_mem (overlap (i := i) (j := j) J hJ hn ht hs sa hb ha hab hbt hac hct hx hy)
      (early a ha le_rfl)
    simpa only [← add_mul, sub_add_cancel] using e

end
end Microstates.ChaosMultiply
