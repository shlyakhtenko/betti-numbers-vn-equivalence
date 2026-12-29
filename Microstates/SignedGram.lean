import Microstates.GroupLetters
import Microstates.DiagonalNoise

namespace Microstates.SignedGram
open GroupLetters
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def c : ℂ := (Real.sqrt 2 : ℂ)⁻¹

theorem scale : star c * c = 1/2 := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num),Complex.ofReal_ofNat]
  simp only [c,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,h,one_div]

theorem pair (v w : Fin (m+m) → H) (z : ℂ)
    (h : ∀ i j, ⟪v i,w j⟫_ℂ = if i = j then z else 0) (i j : Fin (m+m)) :
    ⟪c • signed v i,c • signed w j⟫_ℂ = if i = j then z else 0 := by
  rw [inner_smul_left,inner_smul_right,← mul_assoc,← Complex.star_def,scale]
  have lr (a b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd m b := by
    intro e
    have : a.val = m + b.val := congrArg Fin.val e
    omega
  have rl (a b : Fin m) : Fin.natAdd m a ≠ Fin.castAdd m b := (lr b a).symm
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [signed,Fin.append_left,Fin.append_right,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,h,map_neg,Complex.conj_I,
      Fin.castAdd_inj,Fin.natAdd_inj,lr,rl,if_false] <;>
    split_ifs <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end
end Microstates.SignedGram
