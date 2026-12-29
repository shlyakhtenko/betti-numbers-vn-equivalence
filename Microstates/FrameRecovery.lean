import Microstates.FrameLimits
import Microstates.FrameIntertwiner

namespace Microstates.FrameRecovery
open MatrixTuple MatrixSize MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns StackColumns Filter Topology RectangularDefect
  CornerChart FrameCoding FrameIntertwiner
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring C] [StarRing C] [Algebra ℂ C] {B : Type} [CStarAlgebra B]
    {p q : A} (D : Chart B A p) (E : Chart C A q) {n r : ℕ}
    (v : Fin n → A) (u : Fin r → A)
    (vp : ∀ i, v i*p = v i) (vs : ∑ i, v i*star (v i) = q)
    (up : ∀ a, p*u a = u a) (uq : ∀ a, u a*q = u a) (us : ∑ a, u a*star (u a) = p)
    {M L : ℕ → ℕ} {S : Subalgebra ℂ (Pair B M)} {τ : B →ₗ[ℂ] ℂ}
    {c : ∀ k, Cut (n*M k) (L k)}

include vp vs up uq us

theorem construct (h : Good S τ)
    (hp : links S (forward D E v 1) (fun k => flat.symm (proj (c k))))
    (hu : ∀ a i, Has S (column D v u a i)) :
    ∃ W : ∀ k, Matrix (Fin (r*L k)) (Fin (M k)) ℂ,
      Tendsto (fun k => size ((W k)ᴴ * W k - 1)) atTop (𝓝 0) ∧
      ∀ (b : B) (x : ∀ k, Mat (M k)), paired S b x →
      ∀ y : ∀ k, Blocks r (L k),
        (∀ a l, acts S c (forward D E v (forward E D u b a l)) (fun k => y k a l)) →
        Tendsto (fun k => defect (flat (y k)*W k - W k*x k)) atTop (𝓝 0) := by
  choose w hw using fun a => CompressedColumns.lift hp (hu a)
    (supported D E v u vp vs up uq a)
  refine ⟨fun k => stack (fun a => w a k),
    FrameLimits.isometry h hw (FrameIntertwiner.gram D v u vp vs up uq us),?_⟩
  intro b x hx y hy
  exact FrameLimits.intertwine h hw hx hy (FrameIntertwiner.intertwine D E v u vp vs up uq us b)

end
end Microstates.FrameRecovery
