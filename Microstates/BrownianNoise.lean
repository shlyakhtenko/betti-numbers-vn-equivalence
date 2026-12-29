import Microstates.TimeIncrements
import Microstates.NoiseKernel
import Microstates.FieldJet

namespace Microstates.BrownianNoise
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

def field : Space ℕ →L[ℝ] Alg (H G) :=
  FieldSeries.map (state (H G)) (independent G) (mem G) (standard G) (symmetric G)

theorem unit (i : ℕ) : field G (TimeChannels.unit i) = noise G i :=
  FieldSeries.single (state (H G)) (independent G) (mem G) (standard G) (symmetric G) i

theorem bound (a : Space ℕ) : ‖field G a‖ ≤ 2 * ‖a‖ :=
  FieldSeries.bound (state (H G)) (independent G) (mem G) (standard G) (symmetric G) a

def motion (j : Fin m) (t : ℝ) := field G (line j (seg 0 t))
def increment (j : Fin m) (a b : ℝ) := field G (normalized j a b)

theorem endpoint (j : Fin m) : motion G j 1 = noise G j.val := by
  rw [motion,TimeIncrements.endpoint,unit]

theorem zero (j : Fin m) : motion G j 0 = 0 := by
  have h := TimeIncrements.length j (le_refl (0 : ℝ))
  rw [sub_self,Real.sqrt_zero,norm_eq_zero] at h
  rw [motion,h,map_zero]

theorem difference (j : Fin m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    motion G j b - motion G j a = field G (line j (seg a b)) := by
  rw [motion,motion,TimeVectors.split ha hab,map_add,map_add,add_sub_cancel_left]

theorem holder (j : Fin m) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖motion G j b - motion G j a‖ ≤ 2 * Real.sqrt (b-a) := by
  rw [difference G j ha hab,← TimeIncrements.length j hab]
  exact bound G _

theorem scaled (j : Fin m) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    motion G j b - motion G j a = Real.sqrt (b-a) • increment G j a b := by
  rw [difference G j ha hab.le,increment,normalized,map_smul,
    smul_inv_smul₀ (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne']

theorem self (j : Fin m) (a b : ℝ) : IsSelfAdjoint (increment G j a b) :=
  FieldSeries.symmetric (state (H G)) (independent G) (mem G) (standard G) (symmetric G) _

theorem law (j : Fin m) {a b : ℝ} (hab : a < b) :
    WickChain.Standard (state (H G)).positiveMap.toLinearMap (increment G j a b) :=
  FieldLaw.standard (state (H G)) (independent G) (mem G) (standard G) (symmetric G)
    _ (TimeIncrements.norm j hab)

theorem free (j : ℕ → Fin m) (a b : ℕ → ℝ) (h : ∀ i, a i < b i)
    (hd : ∀ i k, i ≠ k → j i ≠ j k ∨ b i ≤ a k ∨ b k ≤ a i) :
    Free (state (H G)).positiveMap.toLinearMap
      (WickSpan.sides (pieces G none) (fun i => increment G (j i) (a i) (b i))) :=
  FieldJet.free (state (H G)) (independent G) (mem G) (standard G) (symmetric G)
    _ (TimeIncrements.orthonormal j a b h hd)

theorem inside (a : Space ℕ) : field G a ∈ NoiseKernel.K G := by
  refine WickJoint.twice (state (H G)) (NoiseKernel.partK G)
    (WickJoint.normClose _ (NoiseKernel.K G) ?_)
  have h := FieldSeries.hasSum (state (H G)) (independent G) (mem G) (standard G) (symmetric G) a
  apply isClosed_closure.mem_of_tendsto h
  filter_upwards with s
  apply subset_closure
  apply (NoiseKernel.K G).sum_mem
  intro i _
  rw [← Complex.coe_smul]
  exact (NoiseKernel.K G).smul_mem (NoiseKernel.noise_mem G i) _

end
end Microstates.BrownianNoise
