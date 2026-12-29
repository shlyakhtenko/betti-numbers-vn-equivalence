import Microstates.WickSpan

namespace Microstates.WickOutput
open CutJet CutCovariance WickChain WickWords WickSpan FreeConjugation
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ} {B : StarSubalgebra ℂ A} {s : ℕ → A}

def words (τ : A →ₗ[ℂ] ℂ) (B : StarSubalgebra ℂ A) (s : ℕ → A)
    (i : Option ℕ) : Set A := {x | ∃ j k, Word τ (B : Set A) s i j k x}

theorem expand (u : τ 1 = 1) (sa : ∀ n, star (s n) = s n)
    (hw : ∀ n, Standard τ (s n)) {i : Option ℕ} {y : A}
    (hy : Reduced τ (sides B s) i y) : y ∈ Submodule.span ℂ (words τ B s i) := by
  induction hy with
  | single h z =>
    refine Submodule.span_mono ?_ (centeredSpan u sa hw h z)
    rintro x ⟨k,a⟩
    exact ⟨_,_,.single a⟩
  | @cons i j x y h z ne tail ih =>
    let M := Submodule.span ℂ (words τ B s i)
    have a := centeredSpan u sa hw h z
    clear h z tail
    induction a using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ f g => rw [add_mul]; exact M.add_mem f g
    | smul c _ _ f => rw [smul_mul_assoc]; exact M.smul_mem c f
    | mem x hx =>
      obtain ⟨l,a⟩ := hx
      induction ih using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ f g => rw [mul_add]; exact M.add_mem f g
      | smul c _ _ f => rw [mul_smul_comm]; exact M.smul_mem c f
      | mem y hy =>
        obtain ⟨k,m,b⟩ := hy
        exact Submodule.subset_span ⟨_,_,.cons a ne b⟩

theorem free (u : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (sa : ∀ n, star (s n) = s n) (law : Law τ (B : Set A) s (scalar τ)) :
    Free τ (sides B s) := by
  intro i y h
  have w := expand u sa (HigherWick.standard u B.one_mem law) h
  change y ∈ LinearMap.ker τ
  refine (Submodule.span_le.mpr ?_ : _ ≤ LinearMap.ker τ) w
  rintro x ⟨k,m,a⟩
  exact WickFree.vanishes u B.one_mem tr law a

end
end Microstates.WickOutput
