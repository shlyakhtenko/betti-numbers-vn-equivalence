import Microstates.CornerMass

namespace Microstates.CornerBound
open CornerMass
variable {A : Type*} [CStarAlgebra A] {p q : A} (τ : Trace q)

theorem bound [FiniteDimensional ℂ (Subalgebra.center ℂ A)]
    (sq : star q = q)
    (full : ∀ t : A, t ∈ Subalgebra.center ℂ A → star t = t → t*t = t → t ≠ 0 → t*p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : A, v*star v*v = v → q*v = v →
      (∃ t : A, t ∈ Subalgebra.center ℂ A ∧ star t = t ∧ t*t = t ∧ t ≠ 0 ∧
        t*(star v*v) = t*p) → ε ≤ τ.mass (v*star v) := by
  obtain ⟨ε,hε,h⟩ := lower τ sq full
  refine ⟨ε,hε,?_⟩
  rintro v hv hq ⟨t,hc,hs,he,hn,ht⟩
  have comm := Subalgebra.mem_center_iff.mp hc
  have proj (z : A) (hz : z*z = z) (sz : star z = z) :
      (v*z)*star (v*z) = v*z*star v := by
    rw [star_mul,sz,← mul_assoc,mul_assoc v z z,hz]
  have hm : cut p q t (v*t) := by
    refine ⟨by rw [← mul_assoc,hq],?_,?_⟩
    · rw [proj t he hs,← mul_assoc,comm v,mul_assoc t v (star v),
        mul_assoc t (v*star v) v,hv,← comm v,mul_assoc,he]
    rw [star_mul,hs,← mul_assoc,mul_assoc t (star v) v,mul_assoc t,comm (star v*v),← mul_assoc,he,ht]
  have nonneg : 0 ≤ τ.mass ((v*(1-t))*star (v*(1-t))) := by
    by_cases h0 : v*(1-t) = 0
    · have ht' := τ.add 0 0
      rw [zero_add] at ht'
      rw [h0,zero_mul,add_left_cancel (show τ.mass 0 + τ.mass 0 = τ.mass 0 + 0 by
        rw [add_zero]; exact ht'.symm)]
    exact (τ.pos _ (by rw [← mul_assoc,hq]) h0).le
  have sum : v*star v = v*t*star (v*t) + v*(1-t)*star (v*(1-t)) := by
    rw [proj t he hs,proj (1-t) (by rw [sub_mul,one_mul,mul_sub,mul_one,he,sub_self,sub_zero])
      (by rw [star_sub,star_one,hs]),← add_mul,← mul_add,add_sub_cancel,mul_one]
  have lb := h t _ hc hs he hn hm
  rw [sum,τ.add]
  exact lb.trans (le_add_of_nonneg_right nonneg)

end Microstates.CornerBound
