import Microstates.StepTransfer

namespace Microstates.StepComparison
open CStarAbsorption Complementation StageIdentification StageTests StageDensity
  CanonicalTrace ThreeSteps StageModel Filter StepTransfer SemidirectProduct
open scoped ComplexOrder Topology
noncomputable section
variable {K I H D : Type*} [Group K] [Group H] [Group D] (B : I → Subgroup K)
local instance (L : Type*) [Group L] :
    IsClosed (Alg L : Set (GroupHilbert L →L[ℂ] GroupHilbert L)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra L)
local instance (L : Type*) [Group L] : StarOrderedRing (Alg L) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra L)

set_option maxHeartbeats 1200000 in
theorem finite (j : Stage B →* unitary (Alg D)) (ok : (Stage B →* H) → Prop)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ (r : Stage B →* H) (Φ : Iso H D), ok r ∧
      (∀ k : K, rep Φ (r (inr k)) = j (inr k)) ∧
      ∀ i, d (state D) (rep Φ (r (letter B i))) (j (letter B i)) < δ)
    (E : Set (Stage B →₀ ℂ)) (hE : E.Finite) {ε : ℝ} (he : 0 < ε)
    (ψ : Iso (Stage B) D) (hp : ∀ x ∈ E,
      gap (state D) (eval (rep ψ) x) (eval j x) < ε/2) :
    ∃ (r : Stage B →* H) (q : Iso (Stage B) H), ok r ∧
      ∀ x ∈ E, dist (column (q.e (test (Stage B) x)))
        (column (test H (Finsupp.mapDomain r x))) < ε := by
  choose r Φ hr hk hi using fun n => approx (1/((n : ℕ) + 1 : ℝ)) (by positivity)
  let ρ := fun n => (rep (Φ n)).comp (r n)
  have h (i : I) :
      Tendsto (fun n => d (state D) (ρ n (letter B i)) (j (letter B i))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hi n i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (StageTests.finite (state D) B ρ j (fun k n => hk n k) h
    E hE (half_pos he)).exists
  exact ⟨r n,compare ψ (Φ n),hr n,fun x hx =>
    estimate (r n) ψ (Φ n) j x (hp x hx) (hn x hx)⟩

end
end Microstates.StepComparison
