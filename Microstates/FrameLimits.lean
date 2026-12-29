import Microstates.CompressedColumns
import Microstates.RectangularDefect

namespace Microstates.FrameLimits
open MatrixTuple MatrixSize MatrixFlatten JointTrace JointSequence PolynomialModel
  MatrixCut CompressedColumns StackColumns Filter Topology RectangularDefect
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M L : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n r : ℕ} {c : ∀ k, Cut (n*M k) (L k)}
  {u : Fin r → Fin n → A}
  {w : Fin r → ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ}

theorem stacked (h : Good D τ) (hu : ∀ a, represents D c (u a) (w a)) :
    paired D (∑ a, ∑ i, star (u a i)*u a i)
      (fun k => (stack (fun a => w a k))ᴴ*stack (fun a => w a k)) := by
  simp only [StackColumns.gram]
  exact ModelBlocks.sum (v := fun a k => (w a k)ᴴ*w a k) fun a =>
    CompressedColumns.gram h (hu a)

theorem isometry (h : Good D τ) (hu : ∀ a, represents D c (u a) (w a))
    (he : ∑ a, ∑ i, star (u a i)*u a i = 1) :
    Tendsto (fun k => size ((stack (fun a => w a k))ᴴ*stack (fun a => w a k)-1))
      atTop (𝓝 0) := by
  have hh := stacked h hu
  rw [he] at hh
  apply ModelClosure.zero h
  exact (show (1:A)-1 = 0 by simp) ▸
    (show paired D ((1:A)-1)
      (fun k => (stack (fun a => w a k))ᴴ*stack (fun a => w a k)-1) from D.sub_mem hh D.one_mem)

theorem vanish (h : Good D τ) (hu : ∀ a, represents D c (fun _ => 0) (w a)) :
    Tendsto (fun k => defect (stack (fun a => w a k))) atTop (𝓝 0) := by
  have he := stacked (u := fun _ _ => 0) h hu
  simp only [mul_zero,Finset.sum_const_zero] at he
  have hl := h.moments _ _ he
  have hr := (Complex.continuous_re.tendsto _).comp hl
  simpa only [Function.comp_def,map_zero,Complex.zero_re,Real.sqrt_zero,defect] using hr.sqrt

set_option maxHeartbeats 750000
theorem intertwine (h : Good D τ) (hu : ∀ a, represents D c (u a) (w a))
    {b : A} {x : ∀ k, Mat (M k)} (hb : paired D b x)
    {Z : Fin r → Fin r → Matrix (Fin n) (Fin n) A} {y : ∀ k, Blocks r (L k)}
    (ha : ∀ a b, acts D c (Z a b) (fun k => y k a b))
    (he : ∀ a i, ∑ l, ∑ j, Z a l i j * u l j = u a i * b) :
    Tendsto (fun k => defect (flat (y k)*stack (fun a => w a k) -
      stack (fun a => w a k)*x k)) atTop (𝓝 0) := by
  simp only [StackColumns.left,StackColumns.right,StackColumns.sub]
  refine vanish (c := c) (w := fun a k => (∑ l, y k a l*w l k) - w a k*x k) h ?_
  intro a
  have ht := CompressedColumns.total
    (b := fun l i => ∑ j, Z a l i j*u l j) (y := fun l k => y k a l*w l k)
    (fun l => CompressedColumns.left (ha a l) (hu l))
  simpa only [he,sub_self] using CompressedColumns.sub ht (CompressedColumns.right (hu a) hb)

end
end Microstates.FrameLimits
