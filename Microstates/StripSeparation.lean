import Microstates.StripTotal
import Microstates.PartialPolar

namespace Microstates.StripSeparation
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)

theorem square {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (x : K) :
    (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem swap {T : Op} (ht : T ∈ algebra a) (n : ℕ) :
    ‖T (vector a b n)‖ ^ 2 = ‖star T (vector a b n)‖ ^ 2 := by
  have e := cycle a b n (star_mem ht) ht
  rw [star_eq_adjoint,adjoint_inner_right,← adjoint_inner_left T (adjoint T (vector a b n))] at e
  simpa only [star_eq_adjoint,square] using congrArg Complex.re e

theorem separates {T : Op} (ht : T ∈ algebra a)
    (h : ∀ n, T (vector a b n) = 0) : T = 0 := by
  have hs (n) : star T (vector a b n) = 0 := by
    have e := swap a b ht n
    rw [h,norm_zero,zero_pow (by decide)] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm)
  have he (n : ℕ) (y : Op) (hy : y ∈ algebra a) : T (y (vector a b n)) = 0 := by
    have e := swap a b (mul_mem ht hy) n
    rw [star_mul,mul_apply (star y),hs,map_zero,norm_zero,zero_pow (by decide)] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e)
  apply star_injective
  rw [star_zero]
  apply ContinuousLinearMap.ext
  intro x
  apply StripTotal.cyclic a b
  intro n y hy
  rw [star_eq_adjoint,adjoint_inner_right,he n y hy,inner_zero_left]

theorem null {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : K →L[ℂ] K} (hp : 0 ≤ T) (v : K) (hh : (⟪v,T v⟫_ℂ).re = 0) : T v = 0 := by
  let S := CFC.sqrt T
  have he : star S*S = T := by
    rw [(CFC.sqrt_nonneg T).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ hp]
  rw [← he,mul_apply,star_eq_adjoint,adjoint_inner_right,square] at hh
  have hz : S v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  rw [← he,mul_apply,hz,map_zero]

theorem faithful {T : Op} (ht : T ∈ algebra a) (hp : 0 ≤ T)
    (h : ∀ n, (⟪vector a b n,T (vector a b n)⟫_ℂ).re = 0) : T = 0 :=
  separates a b ht (fun n => null hp _ (h n))

end
end Microstates.StripSeparation
