import Microstates.CentralSeparation

namespace Microstates.CornerCut
open VonNeumannAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem peel (N : VonNeumannAlgebra H) (p q : N.toStarSubalgebra)
    (hp : star p = p) (hq : star q = q) (ep : p*p = p) (eq : q*q = q) :
    ∃ v : N.toStarSubalgebra, v * star v * v = v ∧ v*p = v ∧ q*v = v ∧
      (q = v*star v ∨ ∃ t : N.toStarSubalgebra, t ∈ Subalgebra.center ℂ N.toStarSubalgebra ∧
        star t = t ∧ t*t = t ∧ t ≠ 0 ∧ t*(star v*v) = t*p) := by
  obtain ⟨v,hv,hl,hr,h⟩ := CornerComparison.residual N p q hp hq ep eq
  refine ⟨v,hv,hl,hr,?_⟩
  by_cases he : q = v*star v
  · exact Or.inl he
  obtain ⟨z,hz,sz,ez,hp',hq'⟩ := CentralSeparation.separate N _ _ h
  refine Or.inr ⟨1-z,sub_mem (one_mem _) hz,by rw [star_sub,star_one,sz],
    by rw [sub_mul,one_mul,mul_sub,mul_one,ez,sub_self,sub_zero],?_,?_⟩
  · intro h0
    rw [← sub_eq_zero.mp h0,mul_one] at hq'
    exact he (sub_eq_zero.mp hq')
  have hh : (1-z)*(p-star v*v) = 0 := by rw [sub_mul,one_mul,hp',sub_self]
  rw [mul_sub] at hh
  exact (sub_eq_zero.mp hh).symm

end Microstates.CornerCut
