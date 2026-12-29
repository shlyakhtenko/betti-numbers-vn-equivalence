import Microstates.RotationComposition

namespace Microstates.RotationChain
open CStarAbsorption Filter TraceDistance InverseRotation
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

def sum (U X : ℝ → A) (t : ℝ) (n : ℕ) :=
  step (fun s => star (U s)) X (DyadicMesh.mesh t n) (2^n)

def Limit (U X : ℝ → A) (t : ℝ) (y : A) :=
  Tendsto (fun n => J (sum U X t n)) atTop (𝓝 (J y))

theorem compose {W : ℝ → StarSubalgebra ℂ A} {X Y Z : ℝ → I → A}
    (hx : IncrementLaw.Law L W X) (hy : IncrementLaw.Law L W Y)
    (hz : IncrementLaw.Law L W Z) (i : I)
    (hy0 : Y 0 i = 0) (hz0 : Z 0 i = 0) {U V : ℝ → A}
    (hu : Adapted W U) (hv : Adapted W V)
    (un : ∀ s ≥ 0, U s ∈ unitary A) (vn : ∀ s ≥ 0, V s ∈ unitary A)
    {t : ℝ} (ht : 0 < t)
    (h1 : Limit τ U (fun s => X s i) t (Y t i))
    (h2 : Limit τ V (fun s => X s i) t (Z t i)) :
    Limit τ (fun s => star (U s) * V s) (fun s => Y s i) t (Z t i) := by
  classical
  have f := RotationCauchy.faithful τ
  have h (n : ℕ) := RotationComposition.bound τ hx.mono
    (X := fun s => X s i) (Y := fun s => Y s i) (Z := fun s => Z s i)
    (U := fun s => star (U s)) (V := fun s => star (V s))
    (fun s hs => hx.adapted s hs i) (fun s hs => hy.adapted s hs i)
    (fun s hs => hz.adapted s hs i)
    ((IncrementLaw.increments f hx).centered i) ((IncrementLaw.increments f hy).centered i)
    ((IncrementLaw.increments f hz).centered i)
    (fun s hs => star_mem (hu s hs)) (fun s hs => star_mem (hv s hs))
    (fun s hs => Unitary.star_mem (un s hs)) (fun s hs => Unitary.star_mem (vn s hs))
    (MeshSample.partition ht n)
  unfold Limit at h1 h2 ⊢
  rw [tendsto_iff_dist_tendsto_zero] at h1 h2 ⊢
  have hh := (((h2.pow 2).add (h1.pow 2)).const_mul (2:ℝ)).sqrt
  rw [show (0:ℝ)^2 = 0 by norm_num,zero_add,mul_zero,Real.sqrt_zero] at hh
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hh
  refine (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt ?_)
  simpa only [sum,hz0,hy0,sub_zero,star_mul,star_star,RotationCauchy.sq,map_sub,
    ← dist_eq_norm,dist_comm (J (Z t i)),dist_comm (J (Y t i))] using h n

end
end Microstates.RotationChain
