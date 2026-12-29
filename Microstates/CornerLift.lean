import Microstates.CornerRanks
import Microstates.CornerMoments
import Microstates.CornerCutoff
import Microstates.CornerRecovery
import Microstates.FrameRecovery

namespace Microstates.CornerLift
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns CornerChart BlockDecode Filter Topology MicrostateProfile
  CornerSequence CornerMoments RectangularDefect
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial B]
    {M L : ℕ → ℕ} [∀ k, NeZero (M k)] {D : Subalgebra ℂ (Pair A M)}
    {τ : A →ₗ[ℂ] ℂ} {σ : B →ₗ[ℂ] ℂ} {n m r l K : ℕ} [NeZero n]
    {c : ∀ k, Cut (n*M k) (L k)} {p : Matrix (Fin n) (Fin n) A}
    (E : Chart B (Matrix (Fin n) (Fin n) A) p)

omit [Nontrivial B] in
theorem ranks (h : Good D τ) (hp : links D p (fun k => flat.symm (proj (c k))))
    (hm : Tendsto M atTop atTop) (hn : 0 < ‖mass E τ 1‖)
    (hr : 2 ≤ (r:ℝ)*‖mass E τ 1‖) (hk : ‖mass E τ 1‖ < K) :
    Tendsto L atTop atTop ∧ ∀ᶠ k in atTop, L k ≤ K*M k ∧ M k ≤ r*L k := by
  refine CornerRanks.bounds c ?_ hm hn hr hk
  simpa only [mass,E.unit,AlgEquiv.apply_symm_apply] using ModelBlocks.trace h hp

def shift (a : Fin l → Fin r → Fin r → Fin m) :=
  fun i j k => (a i j k).succ

set_option maxHeartbeats 1600000
theorem realize (h : Good D τ) (hp : links D p (fun k => flat.symm (proj (c k))))
    (hm : Tendsto M atTop atTop) (hn : 0 < ‖mass E τ 1‖)
    (hr : 2 ≤ (r:ℝ)*‖mass E τ 1‖) (hk : ‖mass E τ 1‖ < K)
    (hs : ∀ b, σ b = mass E τ b / mass E τ 1)
    {Y : Fin m → B} (hy : ∀ i, IsSelfAdjoint (Y i)) {R : ℝ}
    (hy' : ∀ i j k, Within D R (E.inc (Y i) j k))
    (a b : Fin l → Fin r → Fin r → Fin m)
    {Z : Fin l → Matrix (Fin r) (Fin r) B} (hz : ∀ i, star (Z i) = Z i)
    (he : ∀ i j k, Y (a i j k) + Complex.I • Y (b i j k) = Z i j k)
    (x : ∀ k, Space l (M k)) {C : ℝ} (hb : ∀ k i, ‖matrix (x k) i‖ ≤ C)
    (W : ∀ k, Matrix (Fin (r*L k)) (Fin (M k)) ℂ)
    (hg : Tendsto (fun k => MatrixSize.size ((W k)ᴴ * W k - 1)) atTop (𝓝 0))
    (hi : ∀ i, ∀ y : ∀ k, Blocks r (L k),
      (∀ j t, acts D c (E.inc (Z i j t)) (fun k => y k j t)) →
        Tendsto (fun k => defect (flat (y k)*W k - W k*matrix (x k) i)) atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) (t : Tolerance) (J : ℕ) :
    ∃ i, Realizes σ (CornerCutoff.enlarge Y (n*(n*R))) (decode (shift a) (shift b)) K d t J (x i) := by
  obtain ⟨hl,hc⟩ := ranks E h hp hm hn hr hk
  let U := CornerCutoff.enlarge Y (n*(n*R))
  obtain ⟨y,hv,hcut⟩ := CornerCutoff.tuple E h hp hy hl hy'
  have ht := CornerMoments.realize E hp h (norm_pos_iff.mp hn) hs hv hcut t
  let F := decode (shift a) (shift b)
  let T := Jung.cutoff U
  have hbound : ∀ᶠ k in atTop, ∀ i, ‖matrix (F (L k) (y k)) i‖ + ‖matrix (x k) i‖ ≤
      r*(r*(T+T))+C := by
    filter_upwards [hl.eventually (eventually_gt_atTop 0),hcut] with k h₁ h₂
    haveI : NeZero (L k) := ⟨h₁.ne'⟩
    exact fun i => add_le_add (BlockNorm.bound _ _ _ h₂ i) (hb k i)
  refine CornerRecovery.realize F hm hl hc x y W hbound hg ?_ hd ht J
  intro i
  simp only [F,CornerDecode.formula]
  apply hi
  apply CornerDecode.read E _ _ h hv (hz i)
  intro j k
  simpa only [shift,CornerCutoff.enlarge,Fin.cons_succ] using he i j k

end
end Microstates.CornerLift
