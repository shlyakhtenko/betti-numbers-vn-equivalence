import Microstates.MartingaleSum
import Microstates.ReverseIntegral

namespace Microstates.WeightedRotation
open CStarAbsorption TraceDistance InverseRotation RotationCauchy
open Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

theorem right {v : A} (hv : v ∈ unitary A) (x : A) :
    ‖J (x*v)‖^2 = ‖J x‖^2 := by
  rw [← RotationCauchy.sq,← RotationCauchy.sq,square,square,star_mul,mul_assoc,
    (faithful τ).trace (star v),mul_assoc,mul_assoc,hv.2,mul_one]

variable {W : ℝ → StarSubalgebra ℂ A} {X Y U V : ℝ → A}
    {u : ℕ → ℝ} {n : ℕ} {t : ℝ}

theorem bound (hm : Monotone W) (hx : Adapted W X) (hy : Adapted W Y)
    (cx : Centered L W X) (cy : Centered L W Y)
    (hu : Adapted W U) (hv : Adapted W V)
    (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (p : Partition u n t) (w : ℝ → ℂ) (r : ℝ) (hw : ∀ k < n, ‖w (u k)‖ ≤ r) :
    ‖J (∑ k ∈ Finset.range n, w (u k) • (error U X Y u k * V (u k)))‖^2 ≤
      r^2 * square L (Y t - Y 0 - step U X u n) := by
  have he (k : ℕ) : error U X Y u k ∈ W (u (k+1)) := by
    have h := hm (p.mono (Nat.le_succ k))
    have ha := h (hu _ (p.nonneg k))
    exact sub_mem (sub_mem (hy _ (p.nonneg _)) (h (hy _ (p.nonneg _))))
      (mul_mem (mul_mem ha (sub_mem (hx _ (p.nonneg _)) (h (hx _ (p.nonneg _))))) (star_mem ha))
  have hc (k : ℕ) (d : A) (hd : d ∈ W (u k)) :
      τ.positiveMap (d * error U X Y u k) = 0 := by
    change L (d * error U X Y u k) = 0
    have h := p.mono (Nat.le_succ k)
    have ha := hu _ (p.nonneg k)
    rw [error,increment,increment,mul_sub,map_sub,cy _ _ (p.nonneg k) h _ hd,
      ← mul_assoc,(faithful τ).trace _ (star (U (u k))),← mul_assoc,← mul_assoc,
      cx _ _ (p.nonneg k) h _ (mul_mem (mul_mem (star_mem ha) hd) ha),sub_zero]
  rw [MartingaleSum.orthogonal τ (hm.comp p.mono) (error U X Y u) (fun k => V (u k)) (fun k => w (u k))
      he (fun k => hv _ (p.nonneg k)) hc n,
    square_error_sum (faithful τ) hm hu hx hy cx cy p,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  simp only [map_smul,norm_smul,mul_pow,right τ (vn _ (p.nonneg k)),
    RotationCauchy.sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw k
    (Finset.mem_range.mp hk)) 2) (sq_nonneg _)

theorem limit (hm : Monotone W) (hx : Adapted W X) (hy : Adapted W Y)
    (cx : Centered L W X) (cy : Centered L W Y)
    (hu : Adapted W U) (hv : Adapted W V)
    (vn : ∀ s ≥ 0, V s ∈ unitary A)
    (ht : 0 < t) (h0 : Y 0 = 0)
    (hlim : Tendsto (fun n => J (step U X (DyadicMesh.mesh t n) (2^n))) atTop (𝓝 (J (Y t))))
    (w : ℝ → ℂ) (r : ℝ) (hw : ∀ s ∈ Set.Icc 0 t, ‖w s‖ ≤ r) :
    Tendsto (fun n => J (∑ k ∈ Finset.range (2^n),
      w (DyadicMesh.mesh t n k) • (error U X Y (DyadicMesh.mesh t n) k *
        V (DyadicMesh.mesh t n k)))) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := J (Y t))).sub hlim).norm.pow 2).const_mul (r^2)
  rw [sub_self,norm_zero,show (0:ℝ)^2 = 0 by norm_num,mul_zero] at h
  have b (n : ℕ) := bound τ hm hx hy cx cy hu hv vn (MeshSample.partition ht n) w r
    (fun k hk => hw _ ⟨(MeshSample.partition ht n).nonneg k,
      (MeshSample.partition ht n).le_end hk.le⟩)
  simp only [h0,sub_zero,RotationCauchy.sq,map_sub] at b
  have h' := (squeeze_zero (fun _ => sq_nonneg _) b h).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at h'
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h'

end
end Microstates.WeightedRotation
