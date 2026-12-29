import Microstates.MeanPair

namespace Microstates.MeanUnitary
open MeanPair InvariantMean CStarAbsorption StageTests
open scoped ComplexOrder
noncomputable section
variable {G A H : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : FaithfulTracialState A) (u : G →* unitary A) (m : Mean G)
    (L : A →ₗ[ℂ] H)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem star_norm (x : A) : ‖J (star x)‖ = ‖J x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner,star_star]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) (τ.tracial _ _)

theorem norm_one : ‖J 1‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner,star_one,one_mul]
  change Real.sqrt (τ.positiveMap 1).re = 1
  rw [τ.normalized,Complex.one_re,Real.sqrt_one]

theorem invariant (hl : ∀ x, ‖L x‖ ≤ ‖J x‖)
    (hd : DenseRange (fun a => J (eval u a))) (v : unitary A) :
    pair u m L v.val v.val = pair u m L 1 1 := by
  have vn : ‖J v.val‖ = 1 := by
    simpa using (right τ v 1).trans (norm_one τ)
  have all (ε : ℝ) (he : 0 < ε) : |pair u m L v.val v.val - pair u m L 1 1| < ε := by
    obtain ⟨a,ha⟩ := hd.exists_dist_lt (J v.val) (half_pos he)
    rw [dist_eq_norm,← map_sub] at ha
    let b := eval u a
    let z := v.val - b
    have hz : ‖J z‖ < ε/2 := ha
    have h₁ := bound τ u m L hl v.val z
    rw [vn,one_mul] at h₁
    have h₂ := bound τ u m L hl (v.val * star z) 1
    have e : ‖J (v.val * star z)‖ = ‖J z‖ :=
      (WordFlow.left_unitary τ v.val v.property _).trans (star_norm τ z)
    rw [norm_one,mul_one,e] at h₂
    have h₃ := add_right τ u m L hl v.val z b
    have h₄ := add_left τ u m L hl (v.val * star z) (v.val * star b) 1
    have h₅ : z + b = v.val := sub_add_cancel _ _
    rw [h₅] at h₃
    rw [← mul_add,← star_add,h₅,v.property.2] at h₄
    have h₆ : pair u m L v.val b = pair u m L (v.val * star b) 1 := balance τ u m L hl _ a
    obtain ⟨lo,hi⟩ := abs_le.mp h₁
    obtain ⟨lo',hi'⟩ := abs_le.mp h₂
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  by_contra h
  exact (lt_irrefl _ (all _ (abs_pos.mpr (sub_ne_zero.mpr h))))

end
end Microstates.MeanUnitary
