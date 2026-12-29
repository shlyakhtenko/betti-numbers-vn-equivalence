import Microstates.CutCovariance

/-! Bilinearity in the two exterior arguments of a cut. -/
namespace Microstates.JetLinear
open CutJet CutCovariance
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I]

structure Bi (d : Cuts A) : Prop where
  addL : ∀ n a b z, d n (a+b) z = d n a z + d n b z
  addR : ∀ n a b z, d n z (a+b) = d n z a + d n z b
  scaleL : ∀ (c : ℂ) n a b, d n (c • a) b = c * d n a b
  scaleR : ∀ (c : ℂ) n a b, d n a (c • b) = c * d n a b

theorem zero : Bi (0 : Cuts A) := by constructor <;> intros <;> simp

variable {d e : Cuts A}

theorem Bi.add (hd : Bi d) (he : Bi e) : Bi (d+e) := by
  constructor <;> intros <;>
    simp only [Pi.add_apply, hd.addL, hd.addR, hd.scaleL, hd.scaleR,
      he.addL, he.addR, he.scaleL, he.scaleR] <;> ring

theorem Bi.scale (hd : Bi d) (c : ℂ) : Bi (c • d) := by
  constructor <;> intros <;>
    simp only [Pi.smul_apply, smul_eq_mul, hd.addL, hd.addR, hd.scaleL, hd.scaleR] <;> ring

theorem Bi.product (hd : Bi d) (he : Bi e) (x y : A) : Bi (prod x y d e) := by
  constructor <;> intros <;>
    simp only [prod, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hd.addL,
      hd.addR, hd.scaleL, hd.scaleR, he.addL, he.addR, he.scaleL, he.scaleR] <;> ring

theorem Bi.single (hd : Bi d) (m : ℕ) : Bi (atom d m) := by
  constructor <;> intros <;> simp only [atom, hd.addL, hd.addR, hd.scaleL, hd.scaleR] <;>
    split <;> simp

theorem input (p : I → A) (τ : A →ₗ[ℂ] ℂ) : Bi (initial p τ) := by
  constructor
  · intro n a b z
    cases n <;> simp [initial, corner, add_mul, Finset.sum_add_distrib]
  · intro n a b z
    cases n <;> simp [initial, corner, mul_add, Finset.sum_add_distrib]
  · intro c n a b
    cases n <;> simp [initial, corner, Finset.mul_sum, mul_assoc]
  · intro c n a b
    cases n <;> simp [initial, corner, Finset.mul_sum, mul_left_comm]

theorem assoc (x y z : A) (d e f : Cuts A) :
    prod (x*y) z (prod x y d e) f = prod x (y*z) d (prod y z e f) := by
  funext n a b
  simp [prod, mul_assoc, add_assoc]

end
end Microstates.JetLinear
