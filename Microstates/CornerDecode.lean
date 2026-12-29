import Microstates.CompressedColumns
import Microstates.BlockDecode
import Microstates.CornerChart

namespace Microstates.CornerDecode
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns CornerChart BlockDecode
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M L : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n m r l : ℕ} {c : ∀ k, Cut (n*M k) (L k)}
  {p a b : Matrix (Fin n) (Fin n) A} {x y : ∀ k, Mat (L k)}

theorem add (ha : acts D c a x) (hb : acts D c b y) :
    acts D c (a+b) (fun k => x k+y k) := by
  unfold acts
  simp only [Matrix.mul_add,Matrix.add_mul,map_add]
  exact fun i j => D.add_mem (ha i j) (hb i j)

theorem scale (z : ℂ) (ha : acts D c a x) :
    acts D c (z • a) (fun k => z • x k) := by
  unfold acts
  simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul]
  exact fun i j => D.smul_mem (ha i j) z

theorem adj (h : Good D τ) (ha : acts D c a x) :
    acts D c (star a) (fun k => star (x k)) := by
  have he (k) : flat.symm ((c k).V * star (x k) * (c k).Vᴴ) =
      star (flat.symm ((c k).V * x k * (c k).Vᴴ)) := by
    apply flat.injective
    rw [MatrixFlatten.adj,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  unfold acts
  simp only [he]
  exact ModelBlocks.adj h ha

variable {B : Type} [Ring B] [StarRing B] [Algebra ℂ B]
  (E : Chart B (Matrix (Fin n) (Fin n) A) p)
  (s t : Fin l → Fin r → Fin r → Fin m)

theorem formula (N : ℕ) (z : Space m N) (i : Fin l) :
    matrix (decode s t N z) i = flat ((1/2:ℂ) • (raw s t z i + star (raw s t z i))) := by
  rw [map_smul,map_add,MatrixFlatten.adj]
  rfl

theorem read (h : Good D τ) {Y : Fin m → B} {z : ∀ k, Space m (L k)}
    (hz : ∀ j, acts D c (E.inc (Y j)) (fun k => matrix (z k) j))
    {Z : Matrix (Fin r) (Fin r) B} (hs : star Z = Z) (i : Fin l)
    (he : ∀ a b, Y (s i a b) + Complex.I • Y (t i a b) = Z a b) (a b : Fin r) :
    acts D c (E.inc (Z a b))
      (fun k => ((1/2:ℂ) • (raw s t (z k) i + star (raw s t (z k) i))) a b) := by
  have hr (a b) : acts D c (E.inc (Z a b)) (fun k => raw s t (z k) i a b) := by
    rw [← he,map_add,map_smul]
    exact add (hz _) (scale _ (hz _))
  have hab : star (Z b a) = Z a b := congrArg (fun U => U a b) hs
  have h₁ := adj h (hr b a)
  rw [← E.adj,hab] at h₁
  have h₂ := scale (1/2:ℂ) (add (hr a b) h₁)
  rw [show (1/2:ℂ) • (E.inc (Z a b) + E.inc (Z a b)) = E.inc (Z a b) by module] at h₂
  exact h₂

end
end Microstates.CornerDecode
