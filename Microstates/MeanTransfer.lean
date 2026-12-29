import Microstates.MeanMask
import Microstates.MeanUnitary
import Microstates.FreeCones

namespace Microstates.MeanTransfer
open CStarAbsorption Complementation StageIdentification CanonicalTrace MeanMask MeanPair
  InvariantMean StageTests
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {G K : Type} [Group G] [Group K]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 2500000

theorem transport (p : Iso G K) (m : Mean G) : FreeCones.Probability K := by
  let u := rep p
  let w := fun (S : Set K) (g : G) => ‖cut S (u g).val‖ ^ 2
  have eq (S : Set K) (x : Alg K) :
      pair u m (cut S) x x = m.avg (fun g => ‖cut S (x * (u g).val)‖ ^ 2) := by
    unfold pair
    congr 1
    funext g
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hb (S : Set K) : Bounded (w S) := by
    have h := bounded (state K) u (cut S) (contraction S) 1 1
    have he : coeff u (cut S) 1 1 = w S := by
      funext g
      rw [coeff,one_mul]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rwa [he] at h
  refine ⟨fun S => m.avg (w S),?_,fun S => m.pos _ (hb S) (fun _ => sq_nonneg _),?_,?_⟩
  · have h (g : G) : cut Set.univ (u g).val = StageDensity.column (u g).val := by
      apply lp.ext
      funext k
      exact Set.indicator_of_mem (Set.mem_univ k) _
    have he : w Set.univ = fun _ => 1 := by
      funext g
      unfold w
      rw [h,norm_column]
      have hn := (StageTests.right (state K) (u g) 1).trans (MeanUnitary.norm_one (state K))
      rw [one_mul] at hn
      rw [hn,one_pow]
    exact (congrArg m.avg he).trans (m.const 1)
  · intro S T h
    exact (congrArg m.avg (funext fun g => MeanMask.sum S T h (u g).val)).trans
      (m.add _ _ (hb S) (hb T))
  · intro k S
    have hh := MeanUnitary.invariant (state K) u m (cut S) (contraction S)
      (StageIdentification.total p) (regular K k)
    rw [eq,eq] at hh
    simp only [one_mul] at hh
    exact (congrArg m.avg (funext fun g => congrArg (fun t : ℝ => t^2)
      (MeanMask.shift S k (u g).val))).trans hh

theorem nonamenable (p : Iso G FreeCones.F) : ¬ Nonempty (Mean G) :=
  fun ⟨m⟩ => FreeCones.impossible (transport p m)

end
end Microstates.MeanTransfer
