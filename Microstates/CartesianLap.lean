import Microstates.CartesianTuple
import Microstates.CommPolynomial

namespace Microstates.CartesianLap
noncomputable section
variable {A : Type} [CStarAlgebra A] {m : ℕ}

def twice (x y : A) := x * (x * y - y * x) - (x * y - y * x) * x

theorem pair (u v y : A) (hu : u*v = 1) (hv : v*u = 1) :
    twice ((1/2 : ℂ) • (u+v)) y + twice ((-Complex.I/2 : ℂ) • (u-v)) y =
      y+y-u*y*v-v*y*u := by
  have aux (c : ℂ) (x : A) : twice (c • x) y = (c*c) • twice x y := by
    simp only [twice,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_smul]
  rw [aux,aux,div_mul_div_comm,div_mul_div_comm,neg_mul_neg,Complex.I_mul_I,neg_div,
    one_mul,neg_smul,← sub_eq_add_neg,← smul_sub]
  have he : twice (u+v) y - twice (u-v) y =
      (2:ℂ) • (u*v*y + v*u*y + y*(u*v) + y*(v*u) -
        (u*y*v + u*y*v + v*y*u + v*y*u)) := by
    rw [two_smul]
    unfold twice
    noncomm_ring
  rw [he,hu,hv,mul_one,one_mul]
  module

theorem step (z : Fin m → A) (hz : ∀ i, z i * star (z i) = 1)
    (hz' : ∀ i, star (z i) * z i = 1) (y : A) :
    CommPolynomial.lap (CartesianTuple.tuple z) y =
      ∑ i, (y+y-z i*y*star (z i)-star (z i)*y*z i) := by
  rw [CommPolynomial.lap,Fin.sum_univ_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [CartesianTuple.tuple,VelocityPair.parts,Fin.append_left,Fin.append_right]
  exact pair _ _ _ (hz i) (hz' i)

end
end Microstates.CartesianLap
