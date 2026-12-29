import Microstates.ChaosDiagonal

namespace Microstates.ChaosContraction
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

open ChaosDiagonal

omit [DecidableEq I] in
theorem simple (hx : Word S t n x) : x ∈ allLayers S t :=
  SetLike.le_def.mp (le_iSup (layer S t) n) (Submodule.subset_span hx)

theorem divide (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hct : c ≤ t)
    (hx : Word S a n x) (hy : Word S a m y) :
    err τ S i j x y a c - (err τ S i j x y a b + err τ S i j x y b c) ∈ allLayers S t := by
  have hleft := simple (Word.node j (ha.trans hab) hbc hct
    (Word.node i ha hab le_rfl (.scalar a) hx) (later hy hab))
  have hright := simple (Word.node i (ha.trans hab) hbc hct
    (.scalar b) (Word.node j ha hab le_rfl hx hy))
  have e : coeff τ i j x a c = coeff τ i j x a b + coeff τ i j x b c := by
    unfold coeff
    split
    · push_cast; ring
    · simp
  convert add_mem hleft hright using 1
  unfold err raw inc
  rw [e, add_smul]
  noncomm_ring

include hJ hn ht hs sa hb in
theorem diagonal (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hx : Word S a n x) (hy : Word S a m y) :
    J (raw S i j x y a b) ∈ ((allLayers S t).map J).topologicalClosure := by
  have he : J (err τ S i j x y a b) ∈ ((allLayers S t).map J).topologicalClosure := by
    refine ChaosBisection.limit J W hs.mono _ (err τ S i j x y) ((4 * ‖x‖ * ‖y‖)^2)
      a b ?_ ?_ hab
    · intro u v hu huv hv
      have x' := ChaosWord.adapted hs (later hx hu)
      have y' := ChaosWord.adapted hs (later hy hu)
      exact ⟨adaptedErr hs (ha.trans hu) huv x' y',
        centered J hJ ht hs sa (ha.trans hu) huv x' y',
        estimate J hJ hn ht hs sa hb (ha.trans hu) huv x' y'⟩
    · intro u v w hu huv hvw hw
      exact divide (ha.trans hu) huv hvw (hw.trans hbt) (later hx hu) (later hy hu)
  have h := Submodule.le_topologicalClosure ((allLayers S t).map J)
    (show J (coeff τ i j x a b • y) ∈ (allLayers S t).map J from
      ⟨_,Submodule.smul_mem _ _ (simple (later hy (hab.trans hbt))),rfl⟩)
  rw [err, map_sub] at he
  simpa only [sub_add_cancel] using add_mem he h

end
end Microstates.ChaosContraction
