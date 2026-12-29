import Microstates.Blocks
import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Microstates.FiniteOrbitClosure
open WithLp Blocks
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "W" => PiLp 2 (fun _ : F => H)
local notation "Op" => (H →L[ℂ] H)

noncomputable def diag (T : Op) (x : W) : W := toLp 2 fun i => T (x i)

omit [CompleteSpace H] in
theorem diag_single [DecidableEq F] (T : Op) (j : F) (v : H) :
    diag T (PiLp.single 2 j v : W) = PiLp.single 2 j (T v) := by
  apply PiLp.ext
  intro i
  simp only [diag, ofLp_toLp, PiLp.single_apply]
  split <;> simp

variable [Fintype F]

theorem inner_diag (T : Op) (x y : W) :
    inner ℂ (diag T x) y = inner ℂ x (diag (star T) y) := by
  simp only [PiLp.inner_apply, diag, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

variable (S : StarSubalgebra ℂ (H →L[ℂ] H)) (K : Submodule ℂ (PiLp 2 (fun _ : F => H))) [K.HasOrthogonalProjection]
  (hK : ∀ T ∈ S, ∀ x ∈ K, diag T x ∈ K)
include hK

theorem commute {T : Op} (hT : T ∈ S) (x : W) :
    K.starProjection (diag T x) = diag T (K.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hK T hT _ (K.starProjection_apply_mem x))
  intro y hy
  have hd : diag T x - diag T (K.starProjection x) = diag T (x - K.starProjection x) := by
    apply PiLp.ext
    intro i
    exact (map_sub T _ _).symm
  rw [hd, inner_diag]
  exact Submodule.starProjection_inner_eq_zero x _ (hK _ (star_mem hT) _ hy)

theorem invariant {x : Op} (hx : x ∈ Set.centralizer (Set.centralizer (S : Set Op)))
    (v : W) (hv : v ∈ K) : diag x v ∈ K := by
  classical
  have hm (i j : F) : block K.starProjection i j ∈ Set.centralizer (S : Set Op) := by
    intro T hT
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,block_apply,block_apply]
    have e := commute S K hK hT (PiLp.single 2 j w)
    rw [diag_single] at e
    exact congrArg (fun z : W => z i) e.symm
  apply Submodule.starProjection_eq_self_iff.mp
  apply PiLp.ext
  intro i
  rw [apply_eq_sum]
  change (∑ j, block K.starProjection i j (x (v j))) = x (v i)
  conv_rhs => rw [← Submodule.starProjection_eq_self_iff.mpr hv,apply_eq_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact DFunLike.congr_fun (hx _ (hm i j)) (v j)

end Microstates.FiniteOrbitClosure
