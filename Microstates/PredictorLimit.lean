import Microstates.PredictorTuple
import Microstates.PredictionDistance

namespace Microstates.PredictorLimit
open Filter Topology MatrixTuple MicrostateProfile UniformLift JointTrace PredictorTuple
open Prediction ChannelRisk TracialAction JacobianScore FisherCut
open scoped ComplexOrder GaussianPacking
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n : ℕ} (X : Fin n → A) (S : ℕ → A) (u : ℝ)

theorem scale : (Real.sqrt (Real.exp u))⁻¹ = level u ^ 2 := by
  rw [show u = u/2 + u/2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le,
    ← Real.exp_neg,level,sq,← Real.exp_add]
  congr 1
  ring

omit [PartialOrder A] [StarOrderedRing A] in
theorem symmetric (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, IsSelfAdjoint (S i)) (i : Fin n) :
    IsSelfAdjoint (noisy X (fun j => S j) u i) := by
  simp only [noisy,Pi.add_apply,Pi.smul_apply,IsSelfAdjoint,star_add,star_smul,
    (hx i).star_eq,(hs i.val).star_eq,Complex.star_def,Complex.conj_ofReal]

theorem limit (hτ : φ 1 = 1) (hs : ∀ i, IsSelfAdjoint (S i)) {Y : Fin n → A}
    (hy : ∀ i, IsSelfAdjoint (Y i)) {P : Predictor n}
    (hP : Represents (noisy X (fun j => S j) u) Y P)
    {M : ℕ → ℕ} {x : ∀ k, Space n (M k)} {s : ∀ k, ℕ → selfAdjoint (Mat (M k))}
    (ht : Tendsto M atTop atTop) {R : ℝ} (hi : Improves φ.toLinearMap X S R M x s) :
    Tendsto (fun k => loss (Real.exp u) (P (M k)) (x k) (fun i => s k i.val)) atTop
      (𝓝 (∑ i, ‖embed φ (S i.val - Y i)‖^2)) := by
  let D := PolynomialModel.model X S x s
  let z : ∀ k, Space n (M k) := fun k i => s k i.val
  let w := fun k => x k + (Real.sqrt (Real.exp u))⁻¹ • z k
  have hz (i : Fin n) : paired D (S i.val) (fun k => matrix (z k) i) :=
    PolynomialModel.noise X S x s i.val
  have hw (i : Fin n) : paired D (noisy X (fun j => S j) u i) (fun k => matrix (w k) i) := by
    simp only [w,matrix_add,matrix_smul,scale,RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact D.add_mem (PolynomialModel.input X S x s i) (D.smul_mem (hz i) _)
  have he := JointTrace.diff D (x := fun k => P (M k) (w k)) (y := z) hz (hP M w D hw)
  have h := norm_limit D (PolynomialModel.limit X S x s hτ ht hi) he
  have e (i : Fin n) : ‖embed φ (S i.val - Y i)‖^2 =
      (φ.toLinearMap ((S i.val - Y i)^2)).re := by
    rw [TracialAction.norm_sq,((hs i.val).sub (hy i)).star_eq,sq]
    rfl
  simp_rw [e,loss,norm_sub_rev (P _ _) _]
  exact h

end
end Microstates.PredictorLimit
