import Microstates.RectangularDefect
import Microstates.CornerSequence

namespace Microstates.CornerRecovery
open MatrixTuple MatrixSize RectangularDefect OrbitCover CornerSequence Filter Topology MicrostateProfile
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M n : ℕ}

theorem near [NeZero N] [NeZero M] (f : Fin N ↪ Fin M)
    (x : Space n N) (y : Space n M) (w : Matrix (Fin M) (Fin N) ℂ)
    {R d : ℝ} (hb : ∀ i, ‖matrix y i‖ + ‖matrix x i‖ ≤ R)
    (hd : (∑ i, 3*(defect (matrix y i*w - w*matrix x i) + R*size (wᴴ*w-1))) < d) :
    Near f d x y := by
  apply BlockPin.recovery f x y (pad f w) (support f w)
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hd
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (intertwine f w _ _) (mul_le_mul (hb i) (gram f w) (MatrixSize.nonneg _)
    ((by positivity : 0 ≤ ‖matrix y i‖ + ‖matrix x i‖).trans (hb i)))

theorem eventual {ι : Type*} {l : Filter ι} {P Q : ι → ℕ} (x : ∀ i, Space n (P i))
    (y : ∀ i, Space n (Q i)) (w : ∀ i, Matrix (Fin (Q i)) (Fin (P i)) ℂ)
    {R : ℝ} (hb : ∀ᶠ i in l, ∀ j, ‖matrix (y i) j‖ + ‖matrix (x i) j‖ ≤ R)
    (hg : Tendsto (fun i => size ((w i)ᴴ*w i-1)) l (𝓝 0))
    (hi : ∀ j, Tendsto (fun i => defect (matrix (y i) j*w i - w i*matrix (x i) j)) l (𝓝 0))
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in l, 0 < P i → ∀ f : Fin (P i) ↪ Fin (Q i), Near f d (x i) (y i) := by
  have h : Tendsto (fun i => ∑ j, 3*(defect (matrix (y i) j*w i - w i*matrix (x i) j)
      + R*size ((w i)ᴴ*w i-1))) l (𝓝 0) := by
    simpa only [mul_zero,add_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun j _ => ((hi j).add (hg.const_mul R)).const_mul 3))
  filter_upwards [hb,h.eventually (gt_mem_nhds hd)] with i hbi hi'
  intro hp f
  haveI : NeZero (P i) := ⟨hp.ne'⟩
  haveI : NeZero (Q i) := ⟨(hp.trans_le (by simpa using Fintype.card_le_of_injective f f.injective)).ne'⟩
  exact near f _ _ (w i) hbi hi'

variable {B : Type*} [NormedRing B] [Algebra ℂ B] {m k K : ℕ}
    {σ : B →ₗ[ℂ] ℂ} {Y : Fin m → B} (D : ∀ M, Space m M → Space n (k*M))

theorem realize {P Q : ℕ → ℕ} (hp : Tendsto P atTop atTop) (hq : Tendsto Q atTop atTop)
    (hc : ∀ᶠ i in atTop, Q i ≤ K*P i ∧ P i ≤ k*Q i)
    (x : ∀ i, Space n (P i)) (y : ∀ i, Space m (Q i))
    (w : ∀ i, Matrix (Fin (k*Q i)) (Fin (P i)) ℂ)
    {R : ℝ} (hb : ∀ᶠ i in atTop, ∀ j, ‖matrix (D (Q i) (y i)) j‖ + ‖matrix (x i) j‖ ≤ R)
    (hg : Tendsto (fun i => size ((w i)ᴴ*w i-1)) atTop (𝓝 0))
    (hi : ∀ j, Tendsto (fun i => defect (matrix (D (Q i) (y i)) j*w i -
      w i*matrix (x i) j)) atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) {t : Tolerance}
    (hy : ∀ᶠ i in atTop, y i ∈ microstates σ Y (Jung.cutoff Y) t (Q i)) (J : ℕ) :
    ∃ i, Realizes σ Y D K d t J (x i) := by
  have h := eventual x (fun i => D (Q i) (y i)) w hb hg hi hd
  obtain ⟨i,hh,hl,hu,h₁,h₃⟩ := (h.and (hc.and (hy.and ((hp.eventually
    (eventually_gt_atTop 0)).and (hq.eventually (eventually_ge_atTop J)))))).exists
  exact ⟨i,Q i,hl.1,h₃,hl.2,y i,hu,hh h₁ _⟩

end
end Microstates.CornerRecovery
