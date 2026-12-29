import Microstates.TraceClip
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! One scalar polynomial clips both the ambient element and every matrix in a bounded sequence. -/
namespace Microstates.PolynomialClip
open scoped Polynomial ComplexOrder
open TraceClip TracialAction Polynomial
noncomputable section
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {r M δ : ℝ}

def good (r M δ : ℝ) (p : ℝ[X]) : Prop :=
  ∀ t ∈ Set.Icc (-M) M, |p.eval t - min r (max (-r) t)| < δ

theorem exists_good (r M : ℝ) (hd : 0 < δ) : ∃ p : ℝ[X], good r M δ p :=
  exists_polynomial_near_of_continuousOn (-M) M (fun t => min r (max (-r) t))
    (by fun_prop) δ hd

omit [PartialOrder B] [StarOrderedRing B] in
theorem near {p : ℝ[X]} (hp : good r M δ p) (hd : 0 ≤ δ)
    {x : B} (hx : IsSelfAdjoint x) (hm : ‖x‖ ≤ M) :
    ‖aeval x p - selfAdjointClip r x‖ ≤ δ := by
  rw [← cfc_polynomial p x hx, selfAdjointClip_eq_cfc_clamp r x hx,
    ← cfc_sub p.eval (fun t => min r (max (-r) t)) x p.continuous.continuousOn (by fun_prop)]
  apply norm_cfc_le hd
  intro t ht
  have hn : ‖t‖ ≤ ‖x‖ := by
    obtain h | h := subsingleton_or_nontrivial B
    · simp [spectrum.of_subsingleton] at ht
    exact spectrum.norm_le_norm_of_mem ht
  rw [Real.norm_eq_abs] at hn ⊢
  exact (hp t (abs_le.mp (hn.trans hm))).le

theorem bounded {p : ℝ[X]} (hp : good r M δ p) (hd : 0 ≤ δ) (hr : 0 ≤ r)
    {x : B} (hx : IsSelfAdjoint x) (hm : ‖x‖ ≤ M) :
    ‖aeval x p‖ ≤ r + δ := by
  linarith [norm_sub_norm_le (aeval x p) (selfAdjointClip r x), near hp hd hx hm,
    selfAdjointClip_norm_le_radius r hr x]

omit [PartialOrder B] [StarOrderedRing B] in
theorem selfadjoint {x : B} (hx : IsSelfAdjoint x) (p : ℝ[X]) :
    IsSelfAdjoint (aeval x p) := by
  rw [← cfc_polynomial p x hx]
  exact cfc_predicate _ _

theorem embed_norm_le (φ : B →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) (x : B) :
    ‖embed φ x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  have h := φ.norm_apply_le_of_nonneg _ (star_mul_self_nonneg x)
  rw [hφ, norm_one, one_mul, CStarRing.norm_star_mul_self, ← sq] at h
  exact (Complex.re_le_norm _).trans h

end
end Microstates.PolynomialClip
