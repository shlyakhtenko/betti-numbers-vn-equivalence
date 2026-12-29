import Microstates.RotationCauchy
import Microstates.ProjectedLimit

namespace Microstates.GridError
open CStarAbsorption Filter StepIsometry TraceDistance InverseRotation
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A} {S V : ℝ → I → A}
    {t : ℝ} {T : ℕ → ℝ} {n : ℕ}

def weighted (F : Finset I) (w : I → ℂ) (V S : ℝ → I → A) (T : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ F, w i • RotationDistance.run (fun r => V r i) (fun r => S r i) T n

omit [PartialOrder A] [StarOrderedRing A] in
theorem integral_eq (F : Finset I) (w : I → ℂ) (V S : ℝ → I → A) (T : ℕ → ℝ) (n : ℕ) :
    integral F S (fun _ => w) (fun r i => star (V r i)) V T n = weighted F w V S T n := by
  simp only [integral,slice,piece,weighted,RotationDistance.run,step,increment,star_star,
    Finset.smul_sum]
  rw [Finset.sum_comm]

omit [PartialOrder A] [StarOrderedRing A] in
theorem original (F : Finset I) (w : I → ℂ) (p : Partition T n t) (h0 : ∀ i, S 0 i = 0) :
    weighted F w (fun _ _ => 1) S T n = ∑ i ∈ F, w i • S t i := by
  unfold weighted
  apply Finset.sum_congr rfl
  intro i _
  simp only [RotationDistance.run,step,increment,star_one,mul_one,one_mul]
  rw [Finset.sum_range_sub (fun k => S (T k) i),p.last,p.zero,h0,sub_zero]

theorem error (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (h0 : ∀ i, S 0 i = 0) (hv : StepIsometry.Adapted W V)
    (hu : ∀ s i, V s i ∈ unitary A) (F : Finset I) (w : I → ℂ) (p : Partition T n t) :
    square τ.positiveMap.toLinearMap ((∑ i ∈ F, w i • S t i) - weighted F w V S T n) =
      ∑ k ∈ Finset.range n, (T (k+1) - T k) *
        ∑ i ∈ F, ‖w i‖^2 * (2 * (1 - ‖τ.positiveMap (V (T k) i)‖^2)) := by
  classical
  have f := RotationCauchy.faithful τ
  have e := integral_sub_square (U := fun _ _ => star (1:A)) (V := fun _ _ => (1:A))
    (X := fun s i => star (V s i)) (Y := V) F (fun _ => w) f (IncrementLaw.increments f h)
    (fun _ _ _ => star_mem (one_mem _)) (fun _ _ _ => one_mem _)
    (fun s hs i => star_mem (hv s hs i)) hv p
  rw [integral_eq F w (fun _ _ => 1),original F w p h0,integral_eq] at e
  rw [e]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [RotationDistance.exact_error f (one_mem (unitary A)) (hu _ _),star_one,one_mul]
  rfl

end
end Microstates.GridError
