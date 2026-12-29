import Microstates.CentralPartition
import Microstates.TraceBlend

namespace Microstates.CentralState
open CStarAbsorption CentralPartition
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : FaithfulTracialState A) {p : A} (hp : Piece p)

def mass (p : A) := (φ.positiveMap p).re

def cond (p : A) : A →ₗ[ℂ] ℂ where
  toFun x := φ.positiveMap (p*x) / φ.positiveMap p
  map_add' x y := by rw [mul_add,map_add,add_div]
  map_smul' c x := by rw [mul_smul_comm,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc]

omit [StarOrderedRing A] in
theorem one (x : A) : cond φ 1 x = φ.positiveMap x := by
  change φ.positiveMap (1*x) / φ.positiveMap 1 = _
  rw [φ.normalized,one_mul,div_one]

include hp

omit [PartialOrder A] [StarOrderedRing A] in
theorem proj : IsStarProjection p := ⟨hp.idem,hp.adj⟩

theorem pos : 0 < mass φ p := by
  have h := (TraceBlend.law φ).strict p hp.ne
  rw [hp.adj,hp.idem] at h
  exact h

theorem scalar : (mass φ p : ℂ) = φ.positiveMap p :=
  Complex.ext rfl (Complex.nonneg_iff.mp (φ.positiveMap.map_nonneg (proj hp).nonneg)).2

omit [StarOrderedRing A] in
theorem cycle (x y : A) : cond φ p (x*y) = cond φ p (y*x) := by
  change φ.positiveMap (p*(x*y)) / _ = φ.positiveMap (p*(y*x)) / _
  rw [← mul_assoc,φ.tracial (p*x),← mul_assoc,Subalgebra.mem_center_iff.mp hp.central y,mul_assoc]

theorem nonneg (x : A) (hx : 0 ≤ x) : 0 ≤ cond φ p x := by
  have e : star p*x*p = p*x := by
    rw [hp.adj,mul_assoc,Subalgebra.mem_center_iff.mp hp.central x,← mul_assoc,hp.idem]
  have h : 0 ≤ p*x := e ▸ star_left_conjugate_nonneg hx p
  exact div_nonneg (φ.positiveMap.map_nonneg h) (φ.positiveMap.map_nonneg (proj hp).nonneg)

theorem value (hz : Atom p) (z : A) (hc : z ∈ Subalgebra.center ℂ A)
    (sz : star z = z) (ez : z*z = z) (ψ : FaithfulTracialState A) : cond φ p z = cond ψ p z := by
  change φ.positiveMap (p*z) / φ.positiveMap p = ψ.positiveMap (p*z) / ψ.positiveMap p
  rcases hz z hc sz ez with h|h
  · rw [h,map_zero,map_zero,zero_div,zero_div]
  rw [h,← scalar φ hp,← scalar ψ hp,div_self (by exact_mod_cast (pos φ hp).ne'),
    div_self (by exact_mod_cast (pos ψ hp).ne')]

omit hp in
theorem blend {q r : A} (hq : Piece q) (hr : Piece r) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ x, cond φ (q+r) x =
      a • cond φ q x + (1-a) • cond φ r x := by
  have hq' := pos φ hq
  have hr' := pos φ hr
  let d := mass φ q + mass φ r
  have hd : 0 < d := add_pos hq' hr'
  refine ⟨mass φ q/d,div_pos hq' hd,(div_le_one hd).mpr (le_add_of_nonneg_right hr'.le),?_⟩
  intro x
  have hb : 1-mass φ q/d = mass φ r/d := by rw [one_sub_div hd.ne']; unfold d; rw [add_sub_cancel_left]
  rw [hb,Complex.real_smul,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_div,
    scalar φ hq,scalar φ hr,show (d : ℂ) = φ.positiveMap q + φ.positiveMap r by
      unfold d; rw [Complex.ofReal_add,scalar φ hq,scalar φ hr]]
  simp only [cond,LinearMap.coe_mk,AddHom.coe_mk,add_mul,map_add]
  have eq : φ.positiveMap q ≠ 0 := by rw [← scalar φ hq]; exact_mod_cast hq'.ne'
  have er : φ.positiveMap r ≠ 0 := by rw [← scalar φ hr]; exact_mod_cast hr'.ne'
  field_simp [eq,er]

end
end Microstates.CentralState
