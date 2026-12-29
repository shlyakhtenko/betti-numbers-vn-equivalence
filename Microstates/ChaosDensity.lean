import Microstates.ChaosMultiply

namespace Microstates.ChaosDensity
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

open ChaosMultiply
variable (right : ∀ y, ∃ T : H →L[ℂ] H, ∀ z, T (J z) = J (z*y))
    (left : ∀ y, ∃ T : H →L[ℂ] H, ∀ z, T (J z) = J (y*z))
    (zero : ∀ i, S 0 i = 0)

omit [DecidableEq I] in
theorem invariant {D : Submodule ℂ A} {B : Set A}
    (hadj : ∀ z ∈ B, star z = z)
    (hB : ∀ z ∈ B, ∀ y ∈ D, z*y ∈ D) (hone : (1 : A) ∈ D) (hx : x ∈ StarAlgebra.adjoin ℂ B) :
    x ∈ D := by
  let P (z : A) := ∀ y ∈ D, z*y ∈ D
  have h : P x ∧ P (star x) := by
    induction hx using StarAlgebra.adjoin_induction with
    | mem z hz => rw [hadj z hz]; exact ⟨hB z hz,hB z hz⟩
    | algebraMap z =>
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      constructor <;> intro y hy <;> rw [smul_mul_assoc, one_mul] <;> exact D.smul_mem _ hy
    | star _ _ h => rw [star_star]; exact h.symm
    | add _ _ _ _ h k =>
      rw [star_add]
      exact ⟨fun y hy => by rw [add_mul]; exact add_mem (h.1 y hy) (k.1 y hy),
        fun y hy => by rw [add_mul]; exact add_mem (h.2 y hy) (k.2 y hy)⟩
    | mul _ _ _ _ h k =>
      rw [star_mul]
      exact ⟨fun y hy => by rw [mul_assoc]; exact h.1 _ (k.1 y hy),
        fun y hy => by rw [mul_assoc]; exact k.2 _ (h.2 y hy)⟩
  simpa using h.1 1 hone

def past (S : ℝ → I → A) (t : ℝ) :=
  StarAlgebra.adjoin ℂ {z : A | ∃ u, 0 ≤ u ∧ u ≤ t ∧ ∃ k, S u k = z}

omit [DecidableEq I] in
theorem subset (S : ℝ → I → A) (t : ℝ) :
    allLayers S t ≤ (past S t).toSubalgebra.toSubmodule := by
  refine iSup_le fun n => Submodule.span_le.mpr ?_
  intro z hz
  change Word S t n z at hz
  suffices ∀ u k x, Word S u k x → u ≤ t → x ∈ past S t from this t n z hz le_rfl
  intro u k x hw
  induction hw with
  | scalar => exact fun _ => one_mem _
  | @node a b v _ _ _ _ i ha hab hb _ _ ih jh =>
    intro hv
    have hbt := hb.trans hv
    have hat := hab.trans hbt
    have gen (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) : S r i ∈ past S t :=
      StarAlgebra.subset_adjoin ℂ {z : A | ∃ u, 0 ≤ u ∧ u ≤ t ∧ ∃ k, S u k = z}
        ⟨r,hr,hrt,i,rfl⟩
    exact mul_mem (mul_mem (ih hat) (sub_mem (gen b (ha.trans hab) hbt) (gen a ha hat))) (jh hat)

include hJ hn ht hs sa hb right left zero

theorem polynomial (hx : x ∈ past S t) : x ∈ spanAt J S t := by
  refine invariant ?_ ?_ (inside J (.scalar t)) hx
  · rintro _ ⟨u,hu,_,i,rfl⟩
    exact sa u hu i
  rintro _ ⟨u,hu,hut,i,rfl⟩ y hy
  obtain ⟨T,hT⟩ := left (S u i)
  exact ChaosMultiply.extend J T (f := LinearMap.mulLeft ℂ (S u i)) hT
    (fun _ _ hw => generator J hJ hn ht hs sa hb right zero hw hu hut) hy

theorem dense (t : ℝ) :
    ((allLayers S t).map J).topologicalClosure =
      ((past S t).toSubalgebra.toSubmodule.map J).topologicalClosure := by
  apply le_antisymm (Submodule.topologicalClosure_mono (Submodule.map_mono (subset S t)))
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨z,hz,rfl⟩
  exact polynomial J hJ hn ht hs sa hb right left zero hz

end
end Microstates.ChaosDensity
