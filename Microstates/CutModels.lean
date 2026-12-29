import Microstates.RoundSpectrum
import Microstates.NearModels

namespace Microstates.CutModels
open MatrixTuple MatrixSize MicrostateProfile JointTrace NearModels MatrixCut Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A] {M N : ℕ → ℕ} {n : ℕ}
  {D : Subalgebra ℂ (A × (∀ k, Mat (M k)))} {p : A}
  {x : ∀ k, Mat (M k)} {τ : A →ₗ[ℂ] ℂ}

theorem round (ht : traceLimit D τ atTop) (hp : p*p = p)
    (hx : paired D p x) (ha : ∀ k, (x k).IsHermitian)
    {R : ℝ} (hb : ∀ k, ‖x k‖ ≤ R) :
    ∃ N : ℕ → ℕ, ∃ c : ∀ k, Cut (M k) (N k), models D p (fun k => proj (c k)) := by
  choose N c hc using fun k => RoundSpectrum.rounding (ha k)
  refine ⟨N,c,x,hx,?_,max 1 R,fun k =>
    ⟨(proj_norm _).trans (le_max_left _ _),(hb k).trans (le_max_right _ _)⟩⟩
  let z := fun k => x k * x k - x k
  have hz : paired D (p*p-p) z := D.sub_mem (D.mul_mem hx hx) hx
  have h : Tendsto (fun k => Real.sqrt (tr (z k * z k)).re) atTop
      (𝓝 (Real.sqrt (τ ((p*p-p)*(p*p-p))).re)) :=
    (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp
      (ht ((p*p-p)*(p*p-p)) (fun k => z k * z k) (D.mul_mem hz hz)))
  simp only [hp,sub_self,zero_mul,map_zero,Complex.zero_re,Real.sqrt_zero] at h
  have he (k) : Real.sqrt (tr (z k * z k)).re = size (z k) := by
    have hs : (z k)ᴴ = z k := by
      simp only [z,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,(ha k).eq]
    conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← hs]
    rw [tr_star_mul]
    exact (congrArg Real.sqrt (MatrixSize.square (z k)).symm).trans (Real.sqrt_sq (MatrixSize.nonneg _))
  simp only [he] at h
  exact squeeze_zero (fun k => MatrixSize.nonneg _) hc (by simpa using h.const_mul 2)

theorem compressed [∀ k, NeZero (M k)] (ht : traceLimit D τ atTop)
    (hp : p*p = p) (hn : τ p ≠ 0) (c : ∀ k, Cut (M k) (N k))
    (hc : models D p (fun k => proj (c k))) {X : Fin n → A} {u : ∀ k, Fin n → Mat (M k)}
    (hx : ∀ i, models D (X i) (fun k => u k i)) (hz : ∀ i, X i*p = p*X i)
    (w : List (Fin n)) :
    Tendsto (fun k => tr (word (fun i => compress (c k) (u k i)) w)) atTop
      (𝓝 (τ (p*word X w) / τ p)) := by
  have h := NearModels.limit ht hc
  have hw := words (X := fun i => p * X i) (u := fun k i => proj (c k) * u k i)
    (fun i => product hc (hx i)) w
  have hl := (NearModels.limit ht (product hw hc)).div h hn
  have he : word (fun i => p * X i) w * p = p * word X w := by
    clear hw hl
    induction w with
    | nil => simp [word]
    | cons i w ih =>
      change (p * X i * word _ w) * p = p * (X i * word X w)
      rw [mul_assoc,ih,← mul_assoc,mul_assoc p (X i),hz,← mul_assoc,hp,mul_assoc]
  rw [he] at hl
  apply hl.congr'
  filter_upwards [h.eventually (isOpen_ne.mem_nhds hn)] with k hk
  haveI : NeZero (N k) := ⟨fun h0 => hk (by simp [weight,h0])⟩
  exact (moments (c k) (u k) w).symm

end
end Microstates.CutModels
