import Microstates.WordAAP

namespace Microstates.AlternatingTrace
open WordAAP StageTests CStarAbsorption ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A G : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Group G]
    (τ : FaithfulTracialState A) (v : G →* unitary A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "t" => (τ.positiveMap)

theorem vanish {B : Set A} (hd : denseIn τ v B) {x : A} (hx : x ∈ B) (y : A)
    (h : ∀ g, t (y * (v g).val) = 0) : t (y * x) = 0 := by
  let T := {z : TraceHilbert (faithfulTraceOfState τ) | inner ℂ (J (star y)) z = 0}
  have cl : IsClosed T := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have eq (b : A) : inner ℂ (J (star y)) (J b) = t (y * b) := by
    rw [traceHilbertInclusion_inner,star_star]
    rfl
  rw [← eq]
  change J x ∈ T
  rw [← cl.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨c,hc⟩ := hd x hx ε he
  refine ⟨J (eval v c),?_,?_⟩
  · change inner ℂ _ _ = 0
    rw [eq]
    simp only [eval,Finsupp.sum,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,h,smul_zero,
      Finset.sum_const_zero]
  · rw [dist_comm,dist_eq_norm,← map_sub]
    exact hc

theorem centered {B : Set A} (hd : denseIn τ v B) {x : A} (hx : x ∈ B) (tx : t x = 0)
    (hv : ∀ g, g ≠ 1 → t (v g).val = 0)
    (y : A) (h : ∀ g, g ≠ 1 → t (y * (v g).val) = 0) : t (y * x) = 0 := by
  have a := vanish τ v hd hx (y - t y • (1 : A)) (by
    intro g
    rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul]
    by_cases hg : g = 1
    · rw [hg,map_one]
      change t (y * 1) - t y • t 1 = 0
      rw [mul_one,τ.normalized,smul_eq_mul,mul_one,sub_self]
    · rw [h g hg,hv g hg,smul_zero,sub_zero])
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,tx,smul_zero,sub_zero] at a
  exact a

end
end Microstates.AlternatingTrace
