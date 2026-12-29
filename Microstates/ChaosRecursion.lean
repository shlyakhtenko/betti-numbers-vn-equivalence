import Microstates.ChaosConvolution
import Microstates.ChaosDensitySum
import Microstates.ChaosIntegral
import Microstates.BrownianRecovery

namespace Microstates.ChaosRecursion
open ChaosWord ChaosParseval ChaosPosition TraceProjection Complementation
  StochasticRecovery MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {A G K H : Type*} [CStarAlgebra A] [Group G] [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {τ : A →ₗ[ℂ] ℂ} {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → G × K → A}
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))
    (ht : FaithfulTrace τ) (hs : IncrementLaw.Law τ W S)
    (c : K → G → GroupHilbert G) (V : ℝ → G → A)
    (hv : ∀ t ≥ 0, ∀ g, V t g ∈ W t)
    (v : ℕ → G → ℝ → ℝ)
    (hl : ∀ n g t, energy J (layer S t n) (J (V t g)) = v n g t)
    (hr : ∀ n g h t, 0 ≤ t → energy J (layer S t n) (J (star (V t h) * V t g)) = v n (h⁻¹*g) t)
    (hc : ∀ n g t, ContinuousOn (v n g) (Icc 0 t))
    (hb : ∀ n g t, v n g t ∈ Icc (0 : ℝ) 1)
    {g : G} (hm : BrownianRecovery.Mild τ S V c g)
include hJ ht hs hv hl hr hc hb hm

theorem at_position (n m : ℕ) (t : ℝ) (ht0 : 0 ≤ t) :
    ENNReal.ofReal (energy J (position S t n m) (J (V t g))) =
      FirstSplit.step c g (fun h s => ENNReal.ofReal (v n h s) *
        ENNReal.ofReal (v m (h⁻¹*g) s)) t := by
  classical
  let f := fun h s => v n h s * v m (h⁻¹*g) s
  have hfc : ∀ h, ContinuousOn (f h) (Icc 0 t) :=
    fun h => (hc n h t).mul (hc m _ t)
  have hfb : ∀ h s, s ∈ Icc 0 t → f h s ∈ Icc (0 : ℝ) 1 := by
    intro h s _
    have x := hb n h s
    have y := hb m (h⁻¹*g) s
    exact ⟨mul_nonneg x.1 y.1,(mul_le_of_le_one_right x.1 y.2).trans x.2⟩
  obtain ⟨F,u,q,w,z,hF,hp,hmesh,hw,lim⟩ := hm t ht0
  have e := ChaosIntegral.limit (n := n) (m := m) (w := w)
    (U := fun s i => V s i.1) (V := fun s i => star (V s i.1) * V s g)
    J hJ ht (IncrementLaw.increments ht hs) ht0 hp hmesh hF
    (fun s h i => hv s h i.1) (fun s h i => mul_mem (star_mem (hv s h i.1)) (hv s h g))
    (ChaosDensitySum.continuous c g t f hfc) (StochasticRecovery.summable c g)
    (ChaosDensitySum.bound c g t f hfb)
    (fun i s h => by rw [hw s h i, hl, hr _ _ _ _ h.1]; rfl) lim
  rw [e, ChaosDensitySum.convert_integral c g t f hfc hfb ht0]
  exact congrArg (fun k => FirstSplit.step c g k t) (funext fun h => funext fun s =>
    ENNReal.ofReal_mul (hb n h s).1)

theorem recursion [Countable G] (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) :
    ENNReal.ofReal (v (n+1) g t) =
      FirstSplit.step c g (fun h s => SplitCounts.conv (fun i => ENNReal.ofReal (v i h s))
        (fun i => ENNReal.ofReal (v i (h⁻¹*g) s)) n) t := by
  classical
  let p := fun i h s => ENNReal.ofReal (v i h s)
  have hp : ∀ i h, AEMeasurable (p i h) (volume.restrict (Ioc 0 t)) :=
    fun i h => ((hc i h t).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc |>.ennreal_ofReal
  rw [← ChaosConvolution.add c g t n p hp, ← hl, byPosition J hJ ht
    (IncrementLaw.increments ht hs)]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun i _ =>
      at_position J hJ ht hs c V hv v hl hr hc hb hm i.val (n-i.val) t ht0
  · intros
    exact sq_nonneg _

end
end Microstates.ChaosRecursion
