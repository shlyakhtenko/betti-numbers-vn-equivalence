import Microstates.ProjectedLimit
import Microstates.IncrementLaw
import Microstates.CocycleRates
import Microstates.Inclusion

/-! Filtration recovery for the regular cocycles of Corollary 2.8. -/
namespace Microstates.StochasticRecovery

open Complementation FreeComplements TraceDistance TraceProjection CocycleRates
  Filtration InverseRotation ProjectedLimit Laplacian Set
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

variable {A G J : Type*} [CStarAlgebra A] [Group G] [Fintype J]
  {τ : A →ₗ[ℂ] ℂ} {W B : ℝ → StarSubalgebra ℂ A}
  {S T : ℝ → G × J → A} {V : ℝ → G → A} {α : G → A ≃⋆ₐ[ℂ] A}
  {E : ℝ → A → A} {c : J → G → GroupHilbert G} {F : Finset G} {K : ℝ}

noncomputable def weight (c : J → G → GroupHilbert G) (g : G) (i : G × J) :=
  ‖c i.2 g i.1‖ ^ 2

omit [Group G] in
theorem summable (c : J → G → GroupHilbert G) (g : G) : Summable (weight c g) := by
  refine (summable_prod_of_nonneg (fun i => sq_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  exact (mass c g).summable

theorem clamp {w : G → G → ℝ} {q : ℝ → G → ℝ} {g : G}
    (he : Aggregate.Equation w q g) :
    Aggregate.Equation w (fun s => q (max s 0)) g := by
  intro t ht
  dsimp only
  rw [max_eq_left ht, he t ht]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  simp only [max_eq_left hs.1]

def Converges (τ : A →ₗ[ℂ] ℂ) (S : ℝ → G × J → A) (V : ℝ → G → A)
    (E : ℝ → A → A) (c : J → G → GroupHilbert G) (g : G) : Prop :=
  ∀ t ≥ 0, ProjectedLimit.Approximates τ S (fun s i => V s i.1)
    (fun s i => star (V s i.1) * V s g) E (weight c g) (‖vec c g‖ ^ 2) t
    (V t g - E t (V t g))

variable (ht : FaithfulTrace τ) (hs : IncrementLaw.Law τ W S)
    (hV : ∀ s ≥ 0, ∀ g, V s g ∈ W s) (hu : ∀ s ≥ 0, ∀ g, V s g ∈ unitary A)
    (hv : ∀ s ≥ 0, ∀ g k, V s (g * k) = V s g * α g (V s k))
    (hin : ∀ s ≥ 0, B s ≤ W s) (hE : ∀ s ≥ 0, IsExpectation τ (B s) (E s))
    (hα : ∀ h x, τ (α h x) = τ x) (hi : ∀ s ≥ 0, ∀ h x, α h x ∈ B s ↔ x ∈ B s)
    (hcont : ∀ h, ContinuousOn (fun s => loss τ B V s h) (Ici 0))

include ht hs hV hu hv hin hE hα hi hcont

theorem equation {g : G} (ha : Converges τ S V E c g) :
    Aggregate.Equation (row c) (loss τ B V) g := by
  classical
  refine equation_of_cocycle ht (IncrementLaw.increments ht hs) hV hu hv hin hE hα hi
    (summable c g) (fun _ => sq_nonneg _) (fun h => ?_) hcont ?_
  · rw [tsum_fintype]
    rfl
  · rw [(mass c g).tsum_eq]
    exact ha

variable (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hK : 0 ≤ K)
    (ho : weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)
    (hB : ∀ s ≥ 0, IsClosed (B s : Set A))
    (ha : ∀ g ∈ F, Converges τ S V E c g)

include hgen hF hc hK ho hB ha

theorem membership {t : ℝ} (ht0 : 0 ≤ t) (g : G) : V t g ∈ B t := by
  let p (s : ℝ) := max s 0
  have hp (s : ℝ) : 0 ≤ p s := le_max_right _ _
  have hq (i : G) : Continuous (fun s => loss τ B V (p s) i) :=
    (hcont i).comp_continuous (continuous_id.max continuous_const) (fun s => hp s)
  have he (i : G) (h : i ∈ F) :=
    clamp (equation ht hs hV hu hv hin hE hα hi hcont (ha i h))
  have hv' := Filtration.recover (V := fun s => V (p s)) (D := fun s => B (p s))
    (E := fun s => E (p s)) hgen hF (fun i _ => (mass c i).summable)
    (fun i _ => row_nonneg c i) (inversion c hc) hK ho ht.nonneg ht.faithful ht.trace ht.one
    (fun s _ => hB _ (hp s)) (fun s _ => hE _ (hp s)) hα (fun s _ => hi _ (hp s))
    (fun s _ => hu _ (hp s)) (fun s _ => hv _ (hp s)) (fun i => (hq i).measurable)
    he ht0 g
  simpa only [p, max_eq_left ht0] using hv'

end Microstates.StochasticRecovery
