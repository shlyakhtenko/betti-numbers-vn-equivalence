import Microstates.FibreSpatial
import CStarAbsorption.VonNeumannMonotoneLimits

namespace Microstates.FibreNormal
open FibreSpatial Complementation CStarAbsorption Filter
open scoped Topology
variable {G H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : H ≃ₗᵢ[ℂ] GroupHilbert I)
local notation "B" => (GroupHilbert G →L[ℂ] GroupHilbert G)

theorem normal {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    (T : D → B) (S : B) (hp : ∀ i, 0 ≤ T i) (hm : Monotone T)
    (hs : IsLUB (Set.range T) S) :
    IsLUB (Set.range fun i => amplify G e (T i)) (amplify G e S) := by
  have hm' : Monotone (fun i => amplify G e (T i)) :=
    fun _ _ h => OrderHomClass.mono (amplify G e) (hm h)
  have hb (i : D) : ‖T i‖ ≤ ‖S‖ := CStarAlgebra.norm_le_norm_of_nonneg_of_le (hp i)
    (hs.1 (Set.mem_range_self i))
  have hb' (i : D) : ‖amplify G e (T i)‖ ≤ ‖amplify G e S‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (by simpa only [map_zero] using OrderHomClass.mono (amplify G e) (hp i))
      (OrderHomClass.mono (amplify G e) (hs.1 (Set.mem_range_self i)))
  obtain ⟨R,hr,lim⟩ := monotone_operator_exists_strong_lub _ hm' _ (norm_nonneg _) hb'
  have ht := monotone_operator_tendsto_lub T S hm ‖S‖ (norm_nonneg S) hb hs
  suffices R = amplify G e S by rwa [← this]
  apply ContinuousLinearMap.ext
  intro x
  apply (arrange G e).injective
  apply lp.ext
  funext i
  apply lp.ext
  funext g
  have h := (arrange G e).continuous.tendsto _ |>.comp (lim x)
  have k := ((lp.evalCLM ℂ (fun _ : I => GroupHilbert G) 2 i).continuous.tendsto _).comp h
  have j := ((lp.evalCLM ℂ (fun _ : G => ℂ) 2 g).continuous.tendsto _).comp k
  have l := ((lp.evalCLM ℂ (fun _ : G => ℂ) 2 g).continuous.tendsto _).comp
    (ht (arrange G e x i))
  rw [FibreSpatial.apply G e (amplify G e S x),coord]
  exact tendsto_nhds_unique (j.congr (fun d => coord G e (T d) x i g)) l

end Microstates.FibreNormal
