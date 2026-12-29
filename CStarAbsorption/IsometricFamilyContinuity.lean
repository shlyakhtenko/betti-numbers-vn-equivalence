import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Pointwise continuity of isometries from a dense subset -/
namespace CStarAbsorption

theorem isometricFamily_continuousAt_of_dense
    {T X Y S : Type*} [TopologicalSpace T] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : S → X) (he : DenseRange e) (F : T → X → Y) (hF : ∀ t, Isometry (F t))
    (t₀ : T) (hc : ∀ s, ContinuousAt (fun t => F t (e s)) t₀) (x : X) :
    ContinuousAt (fun t => F t x) t₀ := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp he x (ε / 3) (by positivity)
  have h := Metric.continuousAt_iff'.mp (hc s) (ε / 3) (by positivity)
  filter_upwards [h] with t ht
  have htri := dist_triangle (F t x) (F t (e s)) (F t₀ x)
  have htri' := dist_triangle (F t (e s)) (F t₀ (e s)) (F t₀ x)
  rw [(hF t).dist_eq] at htri
  rw [(hF t₀).dist_eq, dist_comm (e s) x] at htri'
  linarith

end CStarAbsorption
