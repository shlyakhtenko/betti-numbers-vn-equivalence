import Microstates.JonesDistance
import Microstates.Aggregate

/-! Recovery from the projected free Itô identity, for a family of
invariant subalgebras of a fixed tracial algebra. -/
namespace Microstates.Filtration

open Laplacian TraceDistance
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {G A : Type*} [Group G] [CStarAlgebra A]
  {τ : A →ₗ[ℂ] ℂ} {D : ℝ → StarSubalgebra ℂ A} {E : ℝ → A → A}
  {α : G → (A ≃⋆ₐ[ℂ] A)} {V : ℝ → G → A} {w : G → G → ℝ} {K : ℝ} {F : Finset G}

noncomputable def loss (τ : A →ₗ[ℂ] ℂ) (D : ℝ → StarSubalgebra ℂ A)
    (V : ℝ → G → A) (s : ℝ) (g : G) := distanceSq τ (D s) (V s g)

/-- Once the projected integral equation gives the identity for the squared
error, the full group order forces all the unitaries into the subalgebra. -/
theorem recover (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hw : ∀ g ∈ F, Summable (w g)) (hn : ∀ g ∈ F, ∀ h, 0 ≤ w g h)
    (hi : ∀ g h, w g⁻¹ (g⁻¹ * h) = w g h) (hK : 0 ≤ K)
    (ho : weighted (fun h => ∑ g ∈ F, w g h) ≤ K • generators F)
    (hp : ∀ x, 0 ≤ square τ x) (hf : ∀ x, square τ x = 0 → x = 0)
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 1)
    (hD : ∀ s ≥ 0, IsClosed (D s : Set A)) (hE : ∀ s ≥ 0, IsExpectation τ (D s) (E s))
    (hα : ∀ g x, τ (α g x) = τ x) (hinv : ∀ s ≥ 0, ∀ g x, α g x ∈ D s ↔ x ∈ D s)
    (hu : ∀ s ≥ 0, ∀ g, V s g ∈ unitary A)
    (hv : ∀ s ≥ 0, ∀ g h, V s (g * h) = V s g * α g (V s h))
    (hm : ∀ h, Measurable (fun s => loss τ D V s h))
    (he : ∀ g ∈ F, Aggregate.Equation w (loss τ D V) g)
    {t : ℝ} (ht : 0 ≤ t) (g : G) : V t g ∈ D t := by
  have hs : Summable (fun h => ∑ i ∈ F, w i h) := summable_sum hw
  have hj (s : ℝ) (h : 0 ≤ s) := JonesDistance.faithful (hD s h) hf hs ho (hE s h)
    hp htr h1 hα (hinv s h) (hu s h) (hv s h)
  have hq (s : ℝ) (h : 0 ≤ s) (i : G) : loss τ D V s i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨distanceSq_nonneg _ hp _, ?_⟩
    rw [loss, distanceSq_unitary (hE s h) hp h1 (hu s h i)]
    exact sub_le_self _ (hp _)
  have hz (i : G) (hiF : i ∈ F) : loss τ D V t i = 0 :=
    Aggregate.recover hF hw hn hi hm hq (fun s h => (hj s h).1)
      (fun s h => (hj s h).2.2) he hK ht hiF
  exact Recovery.membership_of_generators F hgen hF (fun i x => α i x)
    (D t).toSubalgebra.toSubmonoid (V t) (fun i x hx => (hinv t ht i x).mpr hx)
    (JonesDistance.at_one (hu t ht) (hv t ht)) (hv t ht)
    (fun i hiF => (distanceSq_eq_zero_iff (hE t ht) hp hf _).mp (hz i hiF)) g

end Microstates.Filtration
