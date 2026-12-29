import Microstates.KernelAction

namespace Microstates.DrivingField
open BrownianOrbit BrownianNoise
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

variable {a b : ℝ}

def X (m : ℕ) (a b : ℝ) :=
  BrownianOrbit.orbit G (fun j : Fin m => increment G j a b)

theorem free (m : ℕ) (ha : 0 ≤ a) (hb : a < b) :
    Free (state (H G)).positiveMap.toLinearMap (TimeRestriction.sides ⊥ (X G m a b)) :=
  BrownianOrbit.free G _ (BrownianGrid.disjoint G id (fun _ => a) (fun _ => b)
    (fun _ => ha) (fun _ => hb) (fun _ _ ne => Or.inl ne))

theorem member (m : ℕ) (a b : ℝ) (p : G × Fin m) :
    X G m a b p ∈ TimeRestriction.sides ⊥ (X G m a b) (some p) :=
  StarAlgebra.subset_adjoin ℂ {X G m a b p} (Set.mem_singleton _)

theorem symm (m : ℕ) (a b : ℝ) (p : G × Fin m) : IsSelfAdjoint (X G m a b p) := by
  change star (act G p.1 (increment G p.2 a b)) = act G p.1 (increment G p.2 a b)
  rw [← map_star,(BrownianNoise.self G p.2 a b).star_eq]

theorem standard (m : ℕ) (hb : a < b) (p : G × Fin m) :
    WickChain.Standard (state (H G)).positiveMap.toLinearMap (X G m a b p) :=
  BrownianOrbit.law G p.1 _ (BrownianNoise.law G p.2 hb)

def driver (ha : 0 ≤ a) (hb : a < b) : Space (G × Fin m) →L[ℝ] Alg (H G) :=
  FieldSeries.map (state (H G)) (free G m ha hb) (member G m a b)
    (standard G m hb) (symm G m a b)

variable (ha : 0 ≤ a) (hb : a < b) (w : Space (G × Fin m))

theorem sum : HasSum (fun i => w i • X G m a b i) (driver G ha hb w) :=
  FieldSeries.hasSum (state (H G)) (free G m ha hb) (member G m a b)
    (standard G m hb) (symm G m a b) w

theorem bound : ‖driver G ha hb w‖ ≤ 2 * ‖w‖ :=
  FieldSeries.bound (state (H G)) (free G m ha hb) (member G m a b)
    (standard G m hb) (symm G m a b) w

theorem self : IsSelfAdjoint (driver G ha hb w) :=
  FieldSeries.symmetric (state (H G)) (free G m ha hb) (member G m a b)
    (standard G m hb) (symm G m a b) w

theorem law (hw : ‖w‖ = 1) :
    WickChain.Standard (state (H G)).positiveMap.toLinearMap (driver G ha hb w) :=
  FieldLaw.standard (state (H G)) (free G m ha hb) (member G m a b)
    (standard G m hb) (symm G m a b) w hw

theorem kernel : driver G ha hb w ∈ NoiseKernel.K G := by
  refine WickJoint.twice (state (H G)) (NoiseKernel.partK G)
    (WickJoint.normClose _ (NoiseKernel.K G) ?_)
  apply isClosed_closure.mem_of_tendsto (sum G ha hb w)
  filter_upwards with s
  apply subset_closure
  apply (NoiseKernel.K G).sum_mem
  intro i _
  rw [← Complex.coe_smul]
  exact (NoiseKernel.K G).smul_mem (KernelAction.stable G i.1
    (BrownianNoise.inside G (normalized i.2 a b))) _

end
end Microstates.DrivingField
