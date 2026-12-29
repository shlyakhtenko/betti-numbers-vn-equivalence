import Microstates.InvariantMean
import Microstates.StageTests

namespace Microstates.MeanPair
open InvariantMean CStarAbsorption StageTests
open scoped Classical ComplexOrder InnerProductSpace
noncomputable section
variable {G A H : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : FaithfulTracialState A) (u : G →* unitary A) (m : Mean G)
    (L : A →ₗ[ℂ] H)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def coeff (x y : A) (g : G) : ℝ := (⟪L (x * (u g).val),L (y * (u g).val)⟫_ℂ).re
def pair (x y : A) := m.avg (coeff u L x y)

variable (hl : ∀ x, ‖L x‖ ≤ ‖traceHilbertInclusion (faithfulTraceOfState τ) x‖)
include τ hl

theorem estimate (x y : A) (g : G) :
    |coeff u L x y g| ≤ ‖J x‖ * ‖J y‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact mul_le_mul ((hl _).trans_eq (right τ _ _)) ((hl _).trans_eq (right τ _ _))
    (norm_nonneg _) (norm_nonneg _)

theorem bounded (x y : A) : Bounded (coeff u L x y) := ⟨_,estimate τ u L hl x y⟩

theorem bound (x y : A) : |pair u m L x y| ≤ ‖J x‖ * ‖J y‖ :=
  InvariantMean.bound m (estimate τ u L hl x y)

theorem add_left (x y z : A) : pair u m L (x+y) z = pair u m L x z + pair u m L y z := by
  unfold pair
  rw [← m.add _ _ (bounded τ u L hl x z) (bounded τ u L hl y z)]
  congr 1
  funext g
  simp only [coeff,add_mul,map_add,inner_add_left,Complex.add_re]

theorem add_right (x y z : A) : pair u m L x (y+z) = pair u m L x y + pair u m L x z := by
  unfold pair
  rw [← m.add _ _ (bounded τ u L hl x y) (bounded τ u L hl x z)]
  congr 1
  funext g
  simp only [coeff,add_mul,map_add,inner_add_right,Complex.add_re]

theorem translate (x y : A) (g : G) :
    pair u m L (x*(u g).val) (y*(u g).val) = pair u m L x y := by
  unfold pair
  rw [← m.shift g _ (bounded τ u L hl x y)]
  congr 1
  funext h
  simp only [coeff,map_mul,mul_assoc]
  rfl

theorem single (x : A) (z : ℂ) (g : G) :
    pair u m L x (z • (u g).val) = pair u m L (x * star (z • (u g).val)) 1 := by
  rw [← translate τ u m L hl _ _ g⁻¹,map_inv]
  change pair u m L (x * star (u g).val) ((z • (u g).val) * star (u g).val) = _
  rw [smul_mul_assoc,(u g).property.2,star_smul,mul_smul_comm]
  unfold pair
  congr 1
  funext h
  simp only [coeff,smul_mul_assoc,map_smul,inner_smul_left,inner_smul_right,
    Complex.star_def,starRingEnd_self_apply]

theorem balance (x : A) (a : G →₀ ℂ) :
    pair u m L x (eval u a) = pair u m L (x * star (eval u a)) 1 := by
  unfold eval Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,star_zero,mul_zero,pair]
    congr 1
    funext g
    simp [coeff]
  | @insert g s hg ih =>
    rw [Finset.sum_insert hg,star_add,mul_add,add_left τ u m L hl,add_right τ u m L hl,
      single τ u m L hl,ih]

end
end Microstates.MeanPair
