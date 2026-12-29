import Microstates.SteinPolynomial
import Microstates.GaussianRefresh
import Microstates.AllMoments

namespace Microstates.GaussianStein
open MeasureTheory ProbabilityTheory GUE GaussianRefresh Polynomial
variable {N : ℕ} {i : Labels N} {f g u v : Sample N → ℂ}

structure Diff (i : Labels N) (f g : Sample N → ℂ) : Prop where
  value : AllMoments.finite f
  slope : AllMoments.finite g
  polynomial : ∀ ω : Sample N, ∃ p : Polynomial ℂ, ∀ t : ℝ,
    f (refresh i (ω,t)) = p.eval (t:ℂ) ∧ g (refresh i (ω,t)) = (derivative p).eval (t:ℂ)

theorem Diff.const (i : Labels N) (z : ℂ) : Diff i (fun _ => z) (fun _ => 0) :=
  ⟨AllMoments.const _, AllMoments.const _, fun _ => ⟨C z, fun _ => by simp⟩⟩

theorem Diff.coord (i j : Labels N) :
    Diff i (fun ω => (ω j:ℂ)) (fun _ => if j = i then 1 else 0) := by
  refine ⟨AllMoments.coord j,AllMoments.const _,fun ω => ?_⟩
  by_cases h : j = i
  · subst j
    exact ⟨X, fun t => by simp [refresh]⟩
  · exact ⟨C (ω j:ℂ),fun t => by simp [refresh,h]⟩

theorem Diff.add (h : Diff i f g) (k : Diff i u v) :
    Diff i (fun ω => f ω + u ω) (fun ω => g ω + v ω) := by
  refine ⟨AllMoments.add h.value k.value,AllMoments.add h.slope k.slope,fun ω => ?_⟩
  obtain ⟨p,hp⟩ := h.polynomial ω
  obtain ⟨q,hq⟩ := k.polynomial ω
  exact ⟨p+q,fun t => by simp [(hp t).1,(hp t).2,(hq t).1,(hq t).2]⟩

theorem Diff.mul (h : Diff i f g) (k : Diff i u v) :
    Diff i (fun ω => f ω * u ω) (fun ω => g ω * u ω + f ω * v ω) := by
  refine ⟨AllMoments.mul h.value k.value,
    AllMoments.add (AllMoments.mul h.slope k.value) (AllMoments.mul h.value k.slope),fun ω => ?_⟩
  obtain ⟨p,hp⟩ := h.polynomial ω
  obtain ⟨q,hq⟩ := k.polynomial ω
  exact ⟨p*q,fun t => by simp [derivative_mul,(hp t).1,(hp t).2,(hq t).1,(hq t).2]⟩

theorem integrate (i : Labels N) (hf : AllMoments.finite f) :
    (∫ ω, f ω ∂law N) =
      ∫ ω, ∫ t, f (refresh i (ω,t)) ∂gaussianReal 0 1 ∂law N := by
  have hi := AllMoments.integrable hf
  have hp := preserves i
  have hs : AEStronglyMeasurable f (((law N).prod (gaussianReal 0 1)).map (refresh i)) :=
    hp.map_eq.symm ▸ hi.1
  exact (show (∫ ω, f ω ∂law N) =
      ∫ z, f (refresh i z) ∂(law N).prod (gaussianReal 0 1) by
    simpa only [hp.map_eq] using integral_map hp.measurable.aemeasurable hs).trans
    (integral_prod _ (memLp_one_iff_integrable.mp ((hf 1 (by simp)).comp_measurePreserving hp)))

theorem identity (h : Diff i f g) :
    (∫ ω, (ω i : ℂ) * f ω ∂law N) = ∫ ω, g ω ∂law N := by
  rw [integrate i (AllMoments.mul (AllMoments.coord i) h.value),integrate i h.slope]
  apply integral_congr_ae
  filter_upwards with ω
  obtain ⟨p,hp⟩ := h.polynomial ω
  simp_rw [fun t => (hp t).1,fun t => (hp t).2]
  simpa only [refresh,Function.update_self] using (SteinPolynomial.identity p).2.2

end Microstates.GaussianStein
