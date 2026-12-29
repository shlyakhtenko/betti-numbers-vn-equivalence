import FreeComplements.Analysis.FiniteCoreGlobalFlow
import CStarAbsorption.SeriesContinuity
import CStarAbsorption.SeriesDerivative
import CStarAbsorption.IsometricFamilyContinuity
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuity and all polynomial derivatives of actual finite-core flows

Actual global maps are point-norm continuous on the whole C*-algebra. Every
polynomial curve has exact derivatives alpha_t(D^k a), without applying D to a
completed-algebra point. Mean-value bounds give displacement and fixed kernels.
-/

namespace FreeComplements
open CStarAbsorption Filter
open scoped ComplexOrder Topology
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
variable (τ : FaithfulTracialState C) (S : StarSubalgebra ℂ C)
  (hS : DenseRange S.subtype) (D : S →ₗ[ℂ] S)
  (hD : ∀ a b, D (a * b) = a * D b + D a * b)
  (hstar : ∀ a, D (star a) = star (D a))
  (htrace : ∀ a, τ.positiveMap (D a : C) = 0)
  (r : ℝ)
  (hsum : ∀ a : S, ∀ z : ℂ, ‖z‖ < r →
    Summable (fun k => ‖(z ^ k / (k.factorial : ℂ)) • (D : S → S)^[k] a‖))
  (hr : 0 < r)
local notation "α₀" => finiteCoreGlobalMap τ S hS D hD hstar htrace r hsum hr

theorem finiteCoreGlobalMap_core_continuousAt_zero (a : S) :
    ContinuousAt (fun t : ℝ => α₀ t (a : C)) 0 := by
  have hc := ambientDerivationSeries_continuousAt D (finiteCoreInclusion S) a r
    (hsum a) 0 (by simpa using hr)
  have hc' : ContinuousAt
      (fun t : ℝ => ambientDerivationSeries D (finiteCoreInclusion S) (t : ℂ) a) 0 :=
    hc.comp_of_eq (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) (by simp)
  apply hc'.congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hn] with t ht
  rw [finiteCoreGlobalMap_local τ S hS D hD hstar htrace r hsum hr t ht]
  exact finiteCoreRadiusMap_apply τ S hS D hD hstar htrace r hsum t ht a

theorem finiteCoreGlobalMap_continuousAt_zero (a : C) :
    ContinuousAt (fun t : ℝ => α₀ t a) 0 := by
  apply isometricFamily_continuousAt_of_dense S.subtype hS (fun t a => α₀ t a)
    (finiteCoreGlobalMap_isometry τ S hS D hD hstar htrace r hsum hr) 0 _ a
  exact finiteCoreGlobalMap_core_continuousAt_zero τ S hS D hD hstar htrace r hsum hr

theorem finiteCoreGlobalMap_continuous (a : C) : Continuous (fun t : ℝ => α₀ t a) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hz : ContinuousAt (fun s : ℝ => α₀ (s - t) a) t :=
    (finiteCoreGlobalMap_continuousAt_zero τ S hS D hD hstar htrace r hsum hr a).comp_of_eq
      (show Continuous (fun s : ℝ => s - t) from continuous_id.sub continuous_const).continuousAt
      (sub_self t)
  have htIso := finiteCoreGlobalMap_isometry τ S hS D hD hstar htrace r hsum hr t
  have hc := htIso.continuous.continuousAt.comp hz
  apply hc.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    have h := finiteCoreGlobalMap_add τ S hS D hD hstar htrace r hsum hr t (s - t)
    have he : t + (s - t) = s := by ring
    rw [he] at h
    exact congrArg (fun f : C →⋆ₐ[ℂ] C => f a) h

theorem finiteCoreGlobalMap_hasDerivAt_zero (a : S) :
    HasDerivAt (fun t : ℝ => α₀ t (a : C)) (D a : C) 0 := by
  have hd := ambientDerivationSeries_hasRealDerivAt_zero D (finiteCoreInclusion S) a r hr
    (hsum a)
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hn] with t ht
  rw [finiteCoreGlobalMap_local τ S hS D hD hstar htrace r hsum hr t ht]
  exact finiteCoreRadiusMap_apply τ S hS D hD hstar htrace r hsum t ht a

theorem finiteCoreGlobalMap_hasDerivAt (a : S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => α₀ s (a : C)) (α₀ t (D a : C)) t := by
  let Fℂ : C →L[ℂ] C :=
    { (α₀ t).toLinearMap with
      cont := (finiteCoreGlobalMap_isometry τ S hS D hD hstar htrace r hsum hr t).continuous }
  let F := Fℂ.restrictScalars ℝ
  have hz : HasDerivAt (fun s : ℝ => α₀ (s - t) (a : C)) (D a : C) t := by
    simpa only [one_smul] using
      (finiteCoreGlobalMap_hasDerivAt_zero τ S hS D hD hstar htrace r hsum hr a).scomp_of_eq t
        ((hasDerivAt_id t).sub_const t) (by simp)
  have hd := F.hasFDerivAt.comp_hasDerivAt t hz
  apply hd.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  have h := finiteCoreGlobalMap_add τ S hS D hD hstar htrace r hsum hr t (s - t)
  have he : t + (s - t) = s := by ring
  rw [he] at h
  exact congrArg (fun f : C →⋆ₐ[ℂ] C => f a) h

theorem finiteCoreGlobalMap_iterate_hasDerivAt (a : S) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => α₀ s (((D ^ k) a : S) : C))
      (α₀ t (((D ^ (k + 1)) a : S) : C)) t := by
  simpa only [Module.End.pow_apply, Function.iterate_succ_apply'] using
    finiteCoreGlobalMap_hasDerivAt τ S hS D hD hstar htrace r hsum hr ((D ^ k) a) t

theorem finiteCoreGlobalMap_iteratedDeriv (a : S) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => α₀ t (a : C)) =
      fun t : ℝ => α₀ t (((D ^ k) a : S) : C) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (finiteCoreGlobalMap_iterate_hasDerivAt τ S hS D hD hstar htrace r hsum hr a k t).deriv

theorem finiteCoreGlobalMap_norm (t : ℝ) (a : C) : ‖α₀ t a‖ = ‖a‖ := by
  simpa only [map_zero, dist_zero_right] using
    (finiteCoreGlobalMap_isometry τ S hS D hD hstar htrace r hsum hr t).dist_eq a 0

theorem finiteCoreGlobalMap_displacement_between (a : S) (s t : ℝ) :
    ‖α₀ t (a : C) - α₀ s (a : C)‖ ≤ ‖D a‖ * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (x := s) (y := t)
    (fun u _ =>
      (finiteCoreGlobalMap_hasDerivAt τ S hS D hD hstar htrace r hsum hr a u).hasDerivWithinAt)
    (C := ‖D a‖) (fun u _ => ?_)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ s) (Set.mem_univ t)
  · simpa only [Real.norm_eq_abs] using h
  · exact le_of_eq (finiteCoreGlobalMap_norm τ S hS D hD hstar htrace r hsum hr u (D a : C))

theorem finiteCoreGlobalMap_displacement (a : S) (t : ℝ) :
    ‖α₀ t (a : C) - (a : C)‖ ≤ |t| * ‖D a‖ := by
  have h := finiteCoreGlobalMap_displacement_between τ S hS D hD hstar htrace r hsum hr a 0 t
  rw [finiteCoreGlobalMap_zero] at h
  simpa only [sub_zero, mul_comm] using h

theorem finiteCoreGlobalMap_fixed (a : S) (ha : D a = 0) (t : ℝ) : α₀ t (a : C) = (a : C) := by
  have h := finiteCoreGlobalMap_displacement τ S hS D hD hstar htrace r hsum hr a t
  rw [ha, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end FreeComplements
