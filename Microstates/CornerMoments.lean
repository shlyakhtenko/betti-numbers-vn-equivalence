import Microstates.CompressedColumns
import Microstates.CornerChart

namespace Microstates.CornerMoments
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns CornerChart MicrostateProfile Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M L : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n m : ℕ} {c : ∀ k, Cut (n*M k) (L k)}
  {p a b : Matrix (Fin n) (Fin n) A} {x y : ∀ k, Mat (L k)}

theorem product (ha : acts D c a x) (hb : acts D c b y) :
    acts D c (a*b) (fun k => x k*y k) := by
  have he (k) : (c k).V * (x k*y k) * (c k).Vᴴ =
      ((c k).V * x k * (c k).Vᴴ) * ((c k).V * y k * (c k).Vᴴ) := by
    rw [← Matrix.mul_assoc _ _ (c k).Vᴴ,← Matrix.mul_assoc _ (c k).V,
      Matrix.mul_assoc _ (c k).Vᴴ,(c k).iso,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  unfold acts
  simpa only [he,map_mul] using ModelBlocks.prod ha hb

variable {B : Type} [Ring B] [StarRing B] [Algebra ℂ B]
  (E : Chart B (Matrix (Fin n) (Fin n) A) p)
  (hp : links D p (fun k => flat.symm (proj (c k))))

def mass (τ : A →ₗ[ℂ] ℂ) (b : B) : ℂ := ∑ i, τ (E.inc b i i)

include hp
theorem words {Y : Fin m → B} {v : ∀ k, Space m (L k)}
    (hv : ∀ i, acts D c (E.inc (Y i)) (fun k => matrix (v k) i)) (w : List (Fin m)) :
    acts D c (E.inc (word Y w)) (fun k => word (matrix (v k)) w) := by
  induction w with
  | nil => simpa only [acts,word_nil,E.unit,Matrix.mul_one,proj] using hp
  | cons i w ih =>
    rw [word_cons,E.mul]
    exact product (hv i) ih

theorem limit [NeZero n] [∀ k, NeZero (M k)] (hd : Good D τ) (hn : mass E τ 1 ≠ 0)
    {b : B} (ha : acts D c (E.inc b) x) :
    Tendsto (fun k => tr (x k)) atTop (𝓝 (mass E τ b / mass E τ 1)) := by
  have he : Tendsto (fun k => tr (proj (c k))) atTop (𝓝 (mass E τ 1 / n)) := by
    simpa only [mass,E.unit,AlgEquiv.apply_symm_apply] using ModelBlocks.trace hd hp
  have hx : Tendsto (fun k => tr ((c k).V*x k*(c k).Vᴴ)) atTop (𝓝 (mass E τ b / n)) := by
    simpa only [mass,AlgEquiv.apply_symm_apply] using ModelBlocks.trace hd ha
  have hN : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := hx.div he (div_ne_zero hn hN)
  rw [div_div_div_cancel_right₀ hN] at h
  apply h.congr
  intro k
  simp only [Pi.div_apply]
  rw [weight,tr,tr,Matrix.trace_mul_comm _ (c k).Vᴴ,← Matrix.mul_assoc,
    (c k).iso,Matrix.one_mul]
  have hM : ((n*M k:ℕ):ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (n*M k)
  exact div_div_div_cancel_right₀ hM _ _

theorem realize [NeZero n] [∀ k, NeZero (M k)] (hd : Good D τ) (hn : mass E τ 1 ≠ 0)
    {σ : B →ₗ[ℂ] ℂ} (hs : ∀ b, σ b = mass E τ b / mass E τ 1)
    {Y : Fin m → B} {v : ∀ k, Space m (L k)}
    (hv : ∀ i, acts D c (E.inc (Y i)) (fun k => matrix (v k) i))
    {R : ℝ} (hr : ∀ᶠ k in atTop, ∀ i, ‖matrix (v k) i‖ ≤ R) (t : Tolerance) :
    ∀ᶠ k in atTop, v k ∈ microstates σ Y R t (L k) := by
  have he : ∀ᶠ k in atTop, ∀ w ∈ {w : List (Fin m) | w.length ≤ t.m},
      ‖tr (word (matrix (v k)) w) - σ (word Y w)‖ < t.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin m) t.m)).2 fun w _ => ?_
    simpa only [hs,dist_eq_norm] using Metric.tendsto_nhds.mp
      (limit E hp hd hn (words E hp hv w)) t.γ t.pos
  filter_upwards [hr,he] with k h₁ h₂
  exact ⟨h₁,fun w _ hw => h₂ w hw⟩

end
end Microstates.CornerMoments
