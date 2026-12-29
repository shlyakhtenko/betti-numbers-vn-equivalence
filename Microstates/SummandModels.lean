import Microstates.CutRank
import Microstates.GeneratedModels
import Microstates.CentralModels

namespace Microstates.SummandModels
open MatrixTuple MicrostateProfile UniformLift Filter Topology JointTrace
  PolynomialModel CStarAbsorption CentralPartition CentralState OrbitInvariant
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {n : ℕ} {X : Fin n → A} (φ : FaithfulTracialState A) {p : A}

set_option maxHeartbeats 1200000

theorem restrict (hp : Piece p)
    (h : Approximable φ.positiveMap.toLinearMap (Fin.cons p X) (Jung.cutoff X)) :
    Approximable (cond φ p) X (Jung.cutoff X) := by
  let Y : Fin (n+1) → A := Fin.cons p X
  have pick (k : ℕ) := frequently_atTop.mp (h (accuracy k)) (k+1)
  choose M hM x hx using pick
  haveI : ∀ k, NeZero (M k) := fun k => ⟨by have := hM k; omega⟩
  have hm : Tendsto M atTop atTop := tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hM k)) tendsto_id
  have hi : Improves φ.positiveMap.toLinearMap Y 0 (Jung.cutoff X) M x 0 :=
    improves_of_diagonal fun k => OrbitModel.extend _ _ k
      (le_trans (by norm_num) (Jung.cutoff_ge X)) (hx k)
  have ht := PolynomialModel.limit Y 0 x 0 φ.normalized hm hi
  have h0 : paired (model Y 0 x 0) p (fun k => matrix (x k) 0) := by
    simpa only [Y,Fin.cons_zero] using PolynomialModel.input Y 0 x 0 0
  obtain ⟨N,c,hc⟩ := CutModels.round ht hp.idem h0 (fun k => hermitian (x k) 0)
    (fun k => (hx k).1 0)
  have hn : φ.positiveMap.toLinearMap p ≠ 0 := by
    change φ.positiveMap p ≠ 0
    rw [← scalar φ hp]
    exact_mod_cast (pos φ hp).ne'
  refine CutRank.realize ht hm hn hp.idem c hc
    (u := fun k i => matrix (x k) i.succ) ?_ (fun i => Subalgebra.mem_center_iff.mp hp.central _)
    (fun k i => (hx k).1 i.succ) (fun k i => hermitian (x k) i.succ) _ (fun _ => rfl)
  intro i
  apply NearModels.exact_model _ (fun k => (hx k).1 i.succ)
  simpa only [Y,Fin.cons_succ] using PolynomialModel.input Y 0 x 0 i.succ

theorem piece (hp : Piece p) (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ.positiveMap X)
    (h : Approximable φ.positiveMap.toLinearMap X (Jung.cutoff X)) :
    Approximable (cond φ p) X (Jung.cutoff X) := by
  apply restrict φ hp
  refine GeneratedModels.approx φ.normalized φ.tracial hx ?_ (fun i => hg _) h ?_
  · intro i
    cases i using Fin.cases with
    | zero => simpa using (show IsSelfAdjoint p from hp.adj)
    | succ i => simpa using hx i
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    have hn : ‖star p * p‖ = ‖p‖ * ‖p‖ := CStarRing.norm_star_mul_self
    rw [hp.adj,hp.idem] at hn
    have hle : ‖p‖ ≤ 1 := by nlinarith
    linarith [Jung.cutoff_ge X]
  | succ i => simpa using Jung.cutoff_lt X i

end
end Microstates.SummandModels
