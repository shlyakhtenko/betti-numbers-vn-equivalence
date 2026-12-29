import Microstates.CornerTrace
import Microstates.CornerLaw

namespace Microstates.CornerJet
open ProjectionCorner CornerTrace CStarAbsorption CutJet CutCovariance
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] (s : Support A)
    [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)

def base (B : StarSubalgebra ℂ A) (hp : s.p ∈ B) : StarSubalgebra ℂ (space s) where
  carrier := {x | x.val ∈ B}
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact B.smul_mem hp c
  add_mem' := fun hx hy => B.add_mem hx hy
  mul_mem' := fun hx hy => B.mul_mem hx hy
  star_mem' := fun hx => B.star_mem' hx

theorem left (x : space s) (a : A) : cut s (x.val*a) = x * cut s a := by
  apply Subtype.ext
  change s.p*(x.val*a)*s.p = x.val*(s.p*a*s.p)
  rw [← mul_assoc,x.property.1,← mul_assoc,← mul_assoc,x.property.2]

theorem right (x : space s) (a : A) : cut s (a*x.val) = cut s a * x := by
  apply Subtype.ext
  change s.p*(a*x.val)*s.p = s.p*a*s.p*x.val
  rw [← mul_assoc,mul_assoc (s.p*a),x.property.2,mul_assoc (s.p*a),x.property.1]

local notation "c" => (scale s τ : ℂ)
local notation "t" => τ.positiveMap

def family (X : ℕ → A) (n : ℕ) : space s := c⁻¹ • cut s (X n)

def lift : Cuts (space s) →ₗ[ℂ] Cuts A where
  toFun d n a b := c*t s.p*d n (cut s a) (cut s b)
  map_add' _ _ := by funext n a b; simp [mul_add]
  map_smul' _ _ := by funext n a b; simp; ring

theorem prod_eq (x y : space s) (d e : Cuts (space s)) :
    lift s τ (prod x y d e) = prod x.val y.val (lift s τ d) (lift s τ e) := by
  funext n a b
  simp [prod,lift,left,right,mul_add]

theorem weight (a : A) : t (a*s.p) = t s.p * (state s τ).positiveMap (cut s a) := by
  rw [← restore]
  change t (a*s.p) = t (s.p*a*s.p)
  rw [mul_assoc,τ.tracial s.p,mul_assoc,s.idem]

variable {B : StarSubalgebra ℂ A} (hp : s.p ∈ B) (X : ℕ → A)
include hp in
theorem lift_letter (m : ℕ) :
    Jet B X (scalar τ.positiveMap.toLinearMap) (family s τ X m).val
      (lift s τ (atom (scalar (state s τ).positiveMap.toLinearMap) m)) := by
  have nz : c ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos s τ).ne'
  convert Jet.smul c⁻¹ (CornerCuts.extract s.p τ.positiveMap.toLinearMap (B := B) (s := X) hp m) using 1
  funext n a b
  by_cases h : n = m
  · subst n
    simp only [lift,LinearMap.coe_mk,AddHom.coe_mk,atom,scalar,Pi.smul_apply,CornerCuts.part,if_true,smul_eq_mul]
    change c*t s.p*((state s τ).positiveMap (cut s a)*(state s τ).positiveMap (cut s b)) = c⁻¹*(t (a*s.p)*t (s.p*b))
    rw [τ.tracial s.p b,weight s τ a,weight s τ b,← square s τ]
    field_simp
  · simp [lift,atom,CornerCuts.part,h]

theorem transfer {x d}
    (j : Jet (base s B hp) (family s τ X) (scalar (state s τ).positiveMap.toLinearMap) x d) :
    Jet B X (scalar τ.positiveMap.toLinearMap) x.val (lift s τ d) := by
  induction j with
  | base h => rw [map_zero]; exact .base h
  | letter m => exact lift_letter s τ hp X m
  | add _ _ a b => rw [map_add]; exact .add a b
  | sub _ _ a b => rw [map_sub]; exact .sub a b
  | smul z _ a => rw [map_smul]; exact .smul z a
  | mul _ _ a b => rw [prod_eq]; exact .mul a b

theorem law (L : Law τ.positiveMap.toLinearMap B X (scalar τ.positiveMap.toLinearMap)) :
    Law (state s τ).positiveMap.toLinearMap (base s B hp)
      (family s τ X) (scalar (state s τ).positiveMap.toLinearMap) := by
  intro x d j n
  have e := L (transfer s τ hp X j) n
  have one : cut s 1 = 1 := Subtype.ext (show s.p*1*s.p = s.p by rw [mul_one,s.idem])
  change t (X n*x.val) = c*t s.p*d n (cut s 1) (cut s 1) at e
  rw [one] at e
  apply mul_left_cancel₀ (positive s τ).ne'
  change t s.p * (state s τ).positiveMap (family s τ X n*x) = _
  rw [← restore]
  change t ((c⁻¹ • (s.p*X n*s.p))*x.val) = _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc _ s.p,x.property.1,
    mul_assoc,τ.tracial s.p,mul_assoc,x.property.2,e]
  have nz : c ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos s τ).ne'
  field_simp

end
end Microstates.CornerJet
