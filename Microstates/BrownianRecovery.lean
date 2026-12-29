import Microstates.StochasticRecovery
import Microstates.FutureProjection

/-! Identifying the two filtrations from the unprojected stochastic equation. -/
namespace Microstates.BrownianRecovery

open Complementation FreeComplements TraceDistance TraceProjection CocycleRates
  InverseRotation ProjectedLimit Laplacian StochasticRecovery Filter Set
open scoped Microstates.ProductOrder Topology
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000

variable {A G J : Type*} [CStarAlgebra A] [Group G] [Fintype J]
  {τ : A →ₗ[ℂ] ℂ} {W B : ℝ → StarSubalgebra ℂ A}
  {S T : ℝ → G × J → A} {V : ℝ → G → A} {α : G → A ≃⋆ₐ[ℂ] A}
  {P : ℝ → A →ₗ[ℂ] A} {c : J → G → GroupHilbert G} {F : Finset G} {K : ℝ}

/-- Only the magnitudes of the scalar weights and the fact that the deterministic
term is scalar matter here. -/
def Mild (τ : A →ₗ[ℂ] ℂ) (S : ℝ → G × J → A) (V : ℝ → G → A)
    (c : J → G → GroupHilbert G) (g : G) : Prop :=
  ∀ t ≥ 0, ∃ (F : ℕ → Finset (G × J)) (u : ℕ → ℕ → ℝ) (n : ℕ → ℕ)
    (z : ℝ → G × J → ℂ) (b : ℂ),
    Tendsto F atTop atTop ∧ (∀ m, Partition (u m) (n m) t) ∧ MeshZero u n ∧
    (∀ s ∈ Icc 0 t, ∀ i, ‖z s i‖ ^ 2 =
      Real.exp (-(t - s) * ‖vec c g‖ ^ 2) * weight c g i) ∧
    Tendsto (fun m => square τ (StepIsometry.integral (F m) S z
      (fun s i => V s i.1) (fun s i => star (V s i.1) * V s g) (u m) (n m) -
      (V t g - b • (1 : A)))) atTop (𝓝 0)

omit [Group G] in
theorem project (ht : FaithfulTrace τ) (hs : IncrementLaw.Law τ W S)
    (hf : FutureProjection.Future τ W B S) (hin : ∀ s ≥ 0, B s ≤ W s)
    (hP : ∀ s ≥ 0, IsExpectation τ (B s) (P s)) (hV : ∀ s ≥ 0, ∀ g, V s g ∈ W s)
    {g : G} (ha : Mild τ S V c g) : Converges τ S V (fun s => P s) c g := by
  intro t ht0
  obtain ⟨F,u,n,z,b,hF,hp,hm,hz,hl⟩ := ha t ht0
  refine ⟨F,u,n,z,hF,hp,hm,hz,?_⟩
  refine residual_limit ht (hP t ht0) ((B t).smul_mem (B t).one_mem b) ?_ hl
  intro m
  exact FutureProjection.step ht hf hin hP hs (fun s h i => hV s h i.1)
    (fun s h i => mul_mem (star_mem (hV s h i.1)) (hV s h g)) (F m) z (hp m)

/-- Filtration identification from the forward rotation and the unprojected
mild equation. The expectation is constructed in the trace representation. -/
theorem filtration {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H} {M : ℝ → VonNeumannAlgebra H}
    (ht : FaithfulTrace τ) (hreal : ∀ s, Inclusion.Realizes τ (B s) π ξ (M s))
    (hs : IncrementLaw.Law τ W S) (hT : IncrementLaw.Law τ W T)
    (hs0 : ∀ i, S 0 i = 0) (hT0 : ∀ i, T 0 i = 0)
    (hB : Monotone B) (hin : ∀ s ≥ 0, B s ≤ W s)
    (had : ∀ s ≥ 0, ∀ i, S s i ∈ B s)
    (hf : FutureProjection.Future τ W B S)
    (hV : ∀ s ≥ 0, ∀ g, V s g ∈ W s) (hu : ∀ s ≥ 0, ∀ g, V s g ∈ unitary A)
    (hv : ∀ s ≥ 0, ∀ g k, V s (g * k) = V s g * α g (V s k))
    (hα : ∀ h x, τ (α h x) = τ x) (hi : ∀ s ≥ 0, ∀ h x, α h x ∈ B s ↔ x ∈ B s)
    (hcor : ∀ g, ∀ s t, 0 ≤ s → s ≤ t →
      (τ (star (V s g) * V t g)).re = Real.exp (-(t - s) * ‖vec c g‖ ^ 2 / 2))
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hK : 0 ≤ K)
    (ho : weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)
    (hmild : ∀ g ∈ F, Mild τ S V c g)
    (hrot : ∀ s ≥ 0, ∀ g j, InverseRotation.Approximable τ
      (fun r => star (V r g)) (fun r => T r (g,j)) (fun r => S r (g,j)) s)
    {t : ℝ} (ht0 : 0 ≤ t)
    (hW : GeneratedBy τ (W t) (fun r g j => T r (g,j)) t) : W t = B t := by
  classical
  choose P hP using fun s => Inclusion.expectation (hreal s) ht
  have hE (s : ℝ) (_ : 0 ≤ s) := (hP s).1
  have hcont (g : G) : ContinuousOn (fun s => Filtration.loss τ B V s g) (Ici 0) :=
    LossContinuity.continuousOn_of_correlation ht (E := fun s => P s) hE
      (fun s h => hV s h g) (FutureProjection.past ht hf hin hE) (fun s h => hu s h g) (hcor g)
  have hm (s : ℝ) (h : 0 ≤ s) (g : G) : V s g ∈ B s :=
    membership ht hs hV hu hv hin hE hα hi hcont hgen hF hc hK ho
      (fun r _ => Inclusion.isClosed (hreal r))
      (fun i hiF => project ht hs hf hin hE hV (hmild i hiF)) h g
  exact filtration_eq_of_forward (S := fun r g j => S r (g,j)) ht hs.mono hB
    hin ht0 (hE t ht0) hW hm hu (fun r h g j => had r h (g,j))
    (fun r h g j => hT.adapted r h (g,j)) (fun g j => hs0 (g,j)) (fun g j => hT0 (g,j))
    (fun g j => (IncrementLaw.increments ht hs).centered (g,j))
    (fun g j => (IncrementLaw.increments ht hT).centered (g,j))
    (fun r h _ => hrot r h)

end Microstates.BrownianRecovery
