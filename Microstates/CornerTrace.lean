import Microstates.ProjectionCorner
import Microstates.WickLimit

namespace Microstates.CornerTrace
open ProjectionCorner CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] (s : Support A)

scoped instance order : PartialOrder (space s) := CStarAlgebra.spectralOrder _
scoped instance ordered : StarOrderedRing (space s) := CStarAlgebra.spectralOrderedRing _

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
local notation "t" => τ.positiveMap

theorem positive : 0 < t s.p := by
  have a : star s.p*s.p = s.p := by rw [s.adj,s.idem]
  refine lt_of_le_of_ne (τ.positiveMap.map_nonneg (by rw [← a]; exact star_mul_self_nonneg _)) ?_
  intro e
  exact s.ne (τ.faithful s.p (by rw [a,e]))

theorem witness {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {x y : R} (h : x ≤ y) : ∃ a : R, y - x = star a*a :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)

theorem monotone {x y : space s}
    (h : @LE.le _ (order s).toPreorder.toLE x y) : x.val ≤ y.val := by
  obtain ⟨a,ha⟩ := @witness (space s) _ (order s) (ordered s) x y h
  apply sub_nonneg.mp
  change 0 ≤ (incl s) (y - x)
  rw [ha]
  exact star_mul_self_nonneg a.val

def state : FaithfulTracialState (space s) where
  positiveMap := {
    toFun := fun x => t x.val / t s.p
    map_add' := fun x y => by
      change t (x.val + y.val) / t s.p = _
      rw [map_add,add_div]
    map_smul' := fun c x => by
      change t (c • x.val) / t s.p = c • (t x.val / t s.p)
      rw [map_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc]
    monotone' := fun _ _ h => div_le_div_of_nonneg_right
      (τ.positiveMap.monotone (monotone s h)) (positive s τ).le }
  normalized := div_self (positive s τ).ne'
  faithful := by
    intro a h
    change t (star a.val*a.val) / t s.p = 0 at h
    exact Subtype.ext (τ.faithful _ ((div_eq_zero_iff.mp h).resolve_right (positive s τ).ne'))
  tracial := fun a b => congrArg (· / t s.p) (τ.tracial a.val b.val)

def scale := Real.sqrt (t s.p).re

theorem scale_pos : 0 < scale s τ := Real.sqrt_pos.mpr (Complex.pos_iff.mp (positive s τ)).1

theorem square : (scale s τ : ℂ)*(scale s τ : ℂ) = t s.p := by
  rw [← Complex.ofReal_mul,scale,Real.mul_self_sqrt (Complex.pos_iff.mp (positive s τ)).1.le]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (positive s τ).le).2

theorem restore (x : space s) :
    t x.val = t s.p * (state s τ).positiveMap x :=
  (mul_div_cancel₀ (t x.val) (positive s τ).ne').symm

theorem norm (x : space s) :
    ‖traceHilbertInclusion (faithfulTraceOfState τ) x.val‖ =
      scale s τ * ‖traceHilbertInclusion (faithfulTraceOfState (state s τ)) x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  change Real.sqrt (t (star x*x : space s).val).re =
    scale s τ * Real.sqrt ((state s τ).positiveMap (star x*x)).re
  rw [restore s τ (star x*x),Complex.mul_re,← (Complex.nonneg_iff.mp (positive s τ).le).2,
    zero_mul,sub_zero,Real.sqrt_mul (Complex.pos_iff.mp (positive s τ)).1.le]
  rfl

end
end Microstates.CornerTrace
