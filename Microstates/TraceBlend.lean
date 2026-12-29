import Microstates.TraceResidual
import CStarAbsorption.FaithfulTracialState

namespace Microstates.TraceBlend
open TraceDomination CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem law (φ : FaithfulTracialState A) : Law φ.positiveMap.toLinearMap := by
  refine ⟨φ.tracial,fun x hx => ?_⟩
  have h := Complex.nonneg_iff.mp (φ.positiveMap.map_nonneg (star_mul_self_nonneg x))
  exact lt_of_le_of_ne h.1 (fun he => hx (φ.faithful x (Complex.ext he.symm h.2.symm)))

def normalize (ρ : A →ₗ[ℂ] ℂ) (h : Law ρ) (real : ∀ x, (ρ (star x*x)).im = 0)
    (b : ℝ) (hb : 0 < b) (h1 : ρ 1 = b) : FaithfulTracialState A where
  positiveMap := {
    toLinearMap := (b : ℂ)⁻¹ • ρ
    monotone' := by
      intro x y hxy
      apply sub_nonneg.mp
      change 0 ≤ (b : ℂ)⁻¹ * ρ y - (b : ℂ)⁻¹ * ρ x
      rw [← mul_sub,← map_sub]
      apply mul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mpr ⟨hb.le,rfl⟩))
      obtain ⟨z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hxy)
      rw [hz]
      by_cases hn : z = 0
      · simp [hn]
      exact Complex.nonneg_iff.mpr ⟨(h.strict z hn).le,(real z).symm⟩ }
  normalized := by
    change (b : ℂ)⁻¹ * ρ 1 = 1
    rw [h1,inv_mul_cancel₀ (by exact_mod_cast hb.ne')]
  faithful := by
    intro x hx
    change (b : ℂ)⁻¹ * ρ (star x*x) = 0 at hx
    have he := (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (by exact_mod_cast hb.ne'))
    by_contra hn
    have hp := h.strict x hn
    rw [he,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  tracial := by
    intro x y
    change (b : ℂ)⁻¹ * ρ (x*y) = (b : ℂ)⁻¹ * ρ (y*x)
    rw [h.cycle]

theorem split (φ ψ : FaithfulTracialState A)
    (bound : ∃ c : ℝ, 0 < c ∧ ∀ x : A, 0 ≤ x → (ψ.positiveMap x).re ≤ c*(φ.positiveMap x).re) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ η : FaithfulTracialState A, ∀ x,
      φ.positiveMap x = a • ψ.positiveMap x + (1-a) • η.positiveMap x := by
  obtain ⟨a,ha,ρ,hρ,h⟩ := TraceResidual.split (law φ) (law ψ) bound
  have he (x : A) : φ.positiveMap x = (a : ℂ)*ψ.positiveMap x + ρ x :=
    DFunLike.congr_fun h x
  have h1 : ρ 1 = ((1-a : ℝ) : ℂ) := by
    have hu := he 1
    rw [φ.normalized,ψ.normalized,mul_one] at hu
    rw [Complex.ofReal_sub,Complex.ofReal_one,hu]
    abel
  have hn : (1 : A) ≠ 0 := fun hz => by
    have hu := φ.normalized
    rw [hz,map_zero] at hu
    exact zero_ne_one hu
  have hb := hρ.strict 1 hn
  rw [star_one,one_mul,h1,Complex.ofReal_re] at hb
  have hr (x : A) : (ρ (star x*x)).im = 0 := by
    have e := congrArg Complex.im (he (star x*x))
    have e₁ := (Complex.nonneg_iff.mp (φ.positiveMap.map_nonneg (star_mul_self_nonneg x))).2
    have e₂ := (Complex.nonneg_iff.mp (ψ.positiveMap.map_nonneg (star_mul_self_nonneg x))).2
    rw [Complex.add_im,Complex.mul_im,Complex.ofReal_im,zero_mul,← e₁,← e₂,mul_zero,zero_add,zero_add] at e
    exact e.symm
  refine ⟨a,ha,sub_pos.mp hb,normalize ρ hρ hr _ hb h1,fun x => ?_⟩
  rw [he,Complex.real_smul,Complex.real_smul]
  change _ = _ + ((1-a : ℝ) : ℂ) * (((1-a : ℝ) : ℂ)⁻¹ * ρ x)
  rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hb.ne'),one_mul]

end
end Microstates.TraceBlend
