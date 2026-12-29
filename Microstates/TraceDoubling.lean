import Microstates.ProjectionPacking

namespace Microstates.TraceDoubling
open TracePacking
variable {A : Type*} [CStarAlgebra A]

theorem paste (z a b : A) (sz : star z = z) (ez : z*z = z)
    (sa : star a = a) (ea : a*a = a) (sb : star b = b) (eb : b*b = b)
    (ha : z*a = a) (hb : b*z = 0) :
    star (a+(1-z-b)) = a+(1-z-b) ∧ (a+(1-z-b))*(a+(1-z-b)) = a+(1-z-b) := by
  have h : z*b = 0 := by simpa only [star_mul,sz,sb,star_zero] using congrArg star hb
  obtain ⟨s,e⟩ := diff (star_one A) (one_mul _) sz ez (one_mul _)
  obtain ⟨s',e'⟩ := diff s e sb eb (by rw [sub_mul,one_mul,h,sub_zero])
  have hz : (1-z-b)*z = 0 := by rw [sub_mul,sub_mul,one_mul,ez,hb,sub_self,sub_zero]
  have h₁ : (1-z-b)*a = 0 := by rw [← ha,← mul_assoc,hz,zero_mul]
  have h₂ : a*(1-z-b) = 0 := by simpa only [star_mul,s',sa,star_zero] using congrArg star h₁
  exact ⟨by rw [star_add,sa,s'],by rw [add_mul,mul_add,mul_add,ea,e',h₁,h₂,zero_add,add_zero]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local notation "B" => N.toStarSubalgebra

theorem double [IsClosed (B : Set (H →L[ℂ] H))] (p : B) (sp : star p = p) (ep : p*p = p) :
    ∃ z r : B, z ∈ Subalgebra.center ℂ B ∧ star z = z ∧ z*z = z ∧
      star r = r ∧ r*r = r ∧ ∀ φ : B →ₗ[ℂ] ℂ, (∀ x y, φ (x*y) = φ (y*x)) →
        φ r = φ p + φ p - φ z := by
  obtain ⟨sq,eq⟩ := diff (star_one _) (one_mul _) sp ep (one_mul _)
  obtain ⟨v,hv,hl,hr,h⟩ := CornerComparison.residual N p (1-p) sp sq ep eq
  obtain ⟨z,hc,sz,ez,ha,hb⟩ := CentralSeparation.separate N _ _ h
  have h' : p*star v = star v := by simpa only [star_mul,sp] using congrArg star hl
  obtain ⟨sa,ea⟩ := diff sp ep (show star (star v*v) = star v*v by rw [star_mul,star_star])
    (by rw [mul_assoc,← mul_assoc v,hv]) (by rw [← mul_assoc,h'])
  obtain ⟨sb,eb⟩ := diff sq eq (show star (v*star v) = v*star v by rw [star_mul,star_star])
    (by rw [← mul_assoc,hv]) (by rw [← mul_assoc,hr])
  obtain ⟨sr,er⟩ := paste z _ _ sz ez sa ea sb eb ha hb
  refine ⟨z,_,hc,sz,ez,sr,er,fun φ ht => ?_⟩
  simp only [map_add,map_sub,ht v (star v)]
  abel

end Microstates.TraceDoubling
