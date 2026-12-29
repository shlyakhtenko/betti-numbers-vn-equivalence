import Microstates.LayerParseval
import Microstates.ChaosPosition

/-! Orthogonal projections onto the closures of the simple chaos layers. -/
namespace Microstates.ChaosParseval
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosPosition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))

def proj (D : Submodule ℂ A) := (D.map J).topologicalClosure.starProjection

def energy (D : Submodule ℂ A) (x : H) := ‖proj J D x‖^2

theorem sums {ι : Type*} (D : ι → Submodule ℂ A)
    (ho : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, τ (star x * y) = 0)
    (hinner : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y)) (v : H) :
    HasSum (fun i => energy J (D i) v) (energy J (iSup D) v) := by
  have e := congrArg (fun K : Submodule ℂ H => ‖K.topologicalClosure.starProjection v‖^2)
    (Submodule.map_iSup J D)
  change energy J (iSup D) v = _ at e
  rw [e]
  refine LayerParseval.parseval (fun i => (D i).map J) ?_ v
  rintro i j hij _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (hinner x y).trans (ho i j hij x hx y hy)

def allLayers (S : ℝ → I → A) (t : ℝ) := ⨆ n, layer S t n

theorem characterize (D : Submodule ℂ A) (x y : H)
    (hy : y ∈ (D.map J).topologicalClosure)
    (orth : ∀ z ∈ D, inner ℂ (x-y) (J z) = 0) :
    proj J D x = y := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy
  intro w hw
  refine closure_minimal (s := (D.map J : Set H)) (t := {v | inner ℂ (x-y) v = 0})
    ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hw
  rintro _ ⟨z,hz,rfl⟩
  exact orth z hz

include hJ in
theorem scalar (h1 : τ 1 = 1) (S : ℝ → I → A) (t : ℝ) (x : A) :
    energy J (layer S t 0) (J x) = ‖τ x‖ ^ 2 := by
  have e : proj J (layer S t 0) (J x) = τ x • J 1 := by
    refine characterize J _ _ _ (Submodule.le_topologicalClosure _
      ⟨τ x • (1 : A), Submodule.smul_mem _ _
        (Submodule.subset_span (Word.scalar t)), map_smul J _ _⟩) ?_
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have h : z = 1 := by
        suffices ∀ n, Word S t n z → n = 0 → z = 1 from this 0 hz rfl
        intro n h he
        cases h with
        | scalar => rfl
        | node => omega
      subst z
      rw [inner_eq_zero_symm, inner_sub_right, inner_smul_right, hJ, hJ,
        star_one, one_mul, one_mul, h1, mul_one, sub_self]
    | zero => simp
    | add _ _ _ _ a b => simp [inner_add_right, a, b]
    | smul _ _ _ h => simp [inner_smul_right, h]
  have hnorm : ‖J 1‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hJ, star_one, one_mul, h1]
    simp
  rw [energy, e, norm_smul, mul_pow, hnorm, mul_one]

variable [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)
include hJ ht hs

theorem byDegree (t : ℝ) (v : H) :
    HasSum (fun n => energy J (layer S t n) v) (energy J (allLayers S t) v) :=
  sums J _ (fun _ _ h _ hx _ hy => layers ht hs hx hy h) hJ v

theorem byPosition (t : ℝ) (q : ℕ) (v : H) :
    energy J (layer S t (q+1)) v =
      ∑ i : Fin (q+1), energy J (position S t i.val (q-i.val)) v := by
  rw [decompose]
  refine HasSum.unique (sums J _ ?_ hJ v) (hasSum_fintype _)
  intro i j hij x hx y hy
  exact ChaosPosition.disjoint ht hs hx hy (Or.inl (fun e => hij (Fin.ext e)))

end
end Microstates.ChaosParseval
