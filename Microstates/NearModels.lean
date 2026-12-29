import Microstates.MatrixCut
import Microstates.JointTrace

namespace Microstates.NearModels
open MatrixTuple MatrixSize MicrostateProfile JointTrace Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A] {M : ℕ → ℕ} {n : ℕ}
  {D : Subalgebra ℂ (A × (∀ k, Mat (M k)))} {a b : A}
  {x y : ∀ k, Mat (M k)}

def models (D : Subalgebra ℂ (A × (∀ k, Mat (M k)))) (a : A) (x : ∀ k, Mat (M k)) :=
  ∃ z : ∀ k, Mat (M k), paired D a z ∧
    Tendsto (fun k => size (x k - z k)) atTop (𝓝 0) ∧
    ∃ C : ℝ, ∀ k, ‖x k‖ ≤ C ∧ ‖z k‖ ≤ C

theorem exact_model (h : paired D a x) {C : ℝ} (hb : ∀ k, ‖x k‖ ≤ C) :
    models D a x := by
  refine ⟨x,h,?_,C,fun k => ⟨hb k,hb k⟩⟩
  have hz (k) : size (x k - x k) = 0 :=
    le_antisymm ((le_op _).trans (by simp)) (MatrixSize.nonneg _)
  simp only [hz]
  exact tendsto_const_nhds

theorem product (hx : models D a x) (hy : models D b y) :
    models D (a*b) (fun k => x k * y k) := by
  obtain ⟨z,hz,hl,C,hc⟩ := hx
  obtain ⟨w,hw,hr,B,hb⟩ := hy
  refine ⟨fun k => z k * w k,D.mul_mem hz hw,?_,C*B,fun k => ?_⟩
  · have ht := (hr.const_mul C).add (hl.const_mul B)
    simp only [mul_zero,add_zero] at ht
    refine squeeze_zero (fun k => MatrixSize.nonneg _) (fun k => ?_) ht
    rw [show x k * y k - z k * w k = x k * (y k - w k) + (x k - z k) * w k by
      rw [mul_sub,sub_mul]; abel]
    exact (MatrixSize.add _ _).trans (add_le_add
      ((left _ _).trans (mul_le_mul_of_nonneg_right (hc k).1 (MatrixSize.nonneg _)))
      ((right _ _).trans (mul_le_mul_of_nonneg_right (hb k).2 (MatrixSize.nonneg _))))
  · have hC := (norm_nonneg _).trans (hc k).1
    exact ⟨(norm_mul_le _ _).trans (mul_le_mul (hc k).1 (hb k).1 (norm_nonneg _) hC),
      (norm_mul_le _ _).trans (mul_le_mul (hc k).2 (hb k).2 (norm_nonneg _) hC)⟩

theorem words [∀ k, NeZero (M k)] {X : Fin n → A} {u : ∀ k, Fin n → Mat (M k)}
    (h : ∀ i, models D (X i) (fun k => u k i)) (w : List (Fin n)) :
    models D (word X w) (fun k => word (u k) w) := by
  induction w with
  | nil => exact exact_model D.one_mem (C := 1) (fun k => by simp [word])
  | cons i w ih => exact product (h i) ih

theorem limit {τ : A →ₗ[ℂ] ℂ} (ht : traceLimit D τ atTop) (hx : models D a x) :
    Tendsto (fun k => tr (x k)) atTop (𝓝 (τ a)) := by
  obtain ⟨z,hz,hl,_⟩ := hx
  have he := squeeze_zero (fun k => norm_nonneg _) (fun k => MatrixCut.trace_le (x k - z k)) hl
  have hm := (tendsto_zero_iff_norm_tendsto_zero.mpr he).add (ht a z hz)
  simpa only [tr,Matrix.trace_sub,sub_div,sub_add_cancel,zero_add] using hm

end
end Microstates.NearModels
