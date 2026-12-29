import Microstates.QuotientDistance

namespace Microstates.LocalRecovery
open StochasticRecovery

open Complementation FreeComplements TraceDistance TraceProjection CocycleRates
  Filtration InverseRotation ProjectedLimit Laplacian Set
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

variable {A G J : Type*} [CStarAlgebra A] [Group G] [Fintype J]
  {τ : A →ₗ[ℂ] ℂ} {W B : ℝ → StarSubalgebra ℂ A}
  {S T : ℝ → G × J → A} {V : ℝ → G → A}
  {E : ℝ → A → A} {c : J → G → GroupHilbert G} {F : Finset G} {K : ℝ}

variable (ht : FaithfulTrace τ) (hs : IncrementLaw.Law τ W S)
    (hV : ∀ s ≥ 0, ∀ g, V s g ∈ W s) (hu : ∀ s ≥ 0, ∀ g, V s g ∈ unitary A)
    (hv : ∀ s ≥ 0, QuotientDistance.Law τ (B s) (V s))
    (hin : ∀ s ≥ 0, B s ≤ W s) (hE : ∀ s ≥ 0, IsExpectation τ (B s) (E s))

    (hcont : ∀ h, ContinuousOn (fun s => loss τ B V s h) (Ici 0))

include ht hs hV hu hv hin hE hcont

theorem equation {g : G} (ha : Converges τ S V E c g) :
    Aggregate.Equation (row c) (loss τ B V) g := by
  classical
  have hq (s : ℝ) (hs0 : 0 ≤ s) (h : G) :
      loss τ B V s h ∈ Icc (0 : ℝ) 1 := by
    refine ⟨distanceSq_nonneg _ ht.nonneg _, ?_⟩
    rw [loss, distanceSq_unitary (hE _ hs0) ht.nonneg ht.one (hu s hs0 h)]
    exact sub_le_self _ (ht.nonneg _)
  refine ProjectedLimit.equation (U := fun s i ↦ V s i.1)
    (V := fun s i ↦ star (V s i.1) * V s g)
    ht (IncrementLaw.increments ht hs) (fun s h i ↦ hV s h i.1)
    (fun s h i ↦ mul_mem (star_mem (hV s h i.1)) (hV s h g)) hin hE
    (fun s h i ↦ hu s h i.1)
    (fun s h i ↦ mul_mem (Unitary.star_mem (hu s h i.1)) (hu s h g))
    (StochasticRecovery.summable c g) (fun _ => sq_nonneg _) (fun h => ?_) hcont hq ?_ ?_ ?_
  · rw [tsum_fintype]
    rfl
  · intro s h i
    dsimp only [loss]
    rw [distanceSq_unitary (hE _ h) ht.nonneg ht.one (hu s h i.1), sub_sub_cancel]
  · exact fun s h i => (QuotientDistance.coefficient ht (hE s h) (hu s h) (hv s h) i.1 g).symm
  · intro t h
    rw [(mass c g).tsum_eq]
    exact ⟨_, (distanceSq_eq (hE t h) ht.nonneg (V t g)).symm, ha t h⟩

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
    clamp (LocalRecovery.equation ht hs hV hu hv hin hE hcont (ha i h))
  have hj (s : ℝ) := QuotientDistance.estimate ht (hE _ (hp s)) (hu _ (hp s))
    (hv _ (hp s)) (hB _ (hp s)) (summable_sum (fun i (_ : i ∈ F) => (mass c i).summable)) ho
  have hr (s : ℝ) (_ : 0 ≤ s) (i : G) : loss τ B V (p s) i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨distanceSq_nonneg _ ht.nonneg _, ?_⟩
    rw [loss, distanceSq_unitary (hE _ (hp s)) ht.nonneg ht.one (hu _ (hp s) i)]
    exact sub_le_self _ (ht.nonneg _)
  apply QuotientDistance.propagate ht (hE t ht0) (hu t ht0) (hv t ht0) hgen hF _ g
  intro i hi
  have hz := Aggregate.recover hF (fun j _ => (mass c j).summable)
    (fun j _ => row_nonneg c j) (inversion c hc) (fun j => (hq j).measurable) hr
    (fun s _ => (hj s).1) (fun s _ => (hj s).2.2) he hK ht0 hi
  simpa only [p, max_eq_left ht0, loss] using hz

end Microstates.LocalRecovery
