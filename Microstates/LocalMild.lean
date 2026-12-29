import Microstates.LocalRecovery
import Microstates.BrownianRecovery

namespace Microstates.LocalMild
open Complementation FreeComplements TraceDistance TraceProjection CocycleRates
  Laplacian BrownianRecovery Set
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000

variable {A G J : Type*} [CStarAlgebra A] [Group G] [Fintype J]
  {τ : A →ₗ[ℂ] ℂ} {W B : ℝ → StarSubalgebra ℂ A}
  {S : ℝ → G × J → A} {V : ℝ → G → A}
  {P : ℝ → A →ₗ[ℂ] A} {c : J → G → GroupHilbert G} {F : Finset G} {K : ℝ}

theorem membership (ht : FaithfulTrace τ) (hs : IncrementLaw.Law τ W S)
    (hf : FutureProjection.Future τ W B S) (hin : ∀ s ≥ 0, B s ≤ W s)
    (hP : ∀ s ≥ 0, IsExpectation τ (B s) (P s))
    (hB : ∀ s ≥ 0, IsClosed (B s : Set A))
    (hV : ∀ s ≥ 0, ∀ g, V s g ∈ W s) (hu : ∀ s ≥ 0, ∀ g, V s g ∈ unitary A)
    (hv : ∀ s ≥ 0, QuotientDistance.Law τ (B s) (V s))
    (hcont : ∀ g, LossContinuity.TraceContinuous τ (fun s => V s g))
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hK : 0 ≤ K)
    (ho : weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)
    (hmild : ∀ g ∈ F, Mild τ S V c g)
    {t : ℝ} (ht0 : 0 ≤ t) (g : G) : V t g ∈ B t :=
  LocalRecovery.membership (E := fun s => P s) ht hs hV hu hv hin hP
    (fun i => LossContinuity.continuousOn (E := fun s => P s) ht hP
      (fun s h => hV s h i) (FutureProjection.past ht hf hin hP) (hcont i))
    hgen hF hc hK ho hB
    (fun i h => BrownianRecovery.project ht hs hf hin hP hV (hmild i h)) ht0 g

end Microstates.LocalMild
