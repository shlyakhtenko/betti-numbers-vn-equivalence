import Microstates.WickGeneration
import Microstates.CombinedLaw
import Microstates.BoundedClosure

namespace Microstates.WickJoint
open CStarAbsorption JointCornerWord MomentClosure FreeConjugation
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {ι : Type} (D : Option ι → StarSubalgebra ℂ A)
local notation "t" => τ.positiveMap

theorem closed (hf : Free τ.positiveMap.toLinearMap D) :
    Joint τ (fun i => close τ (D i)) Set.univ := by
  have hc (i : Option ι) : CanCenter τ (D i) 1 :=
    ⟨by rw [τ.normalized]; exact one_ne_zero,
      fun _ h c => (D i).sub_mem h ((D i).smul_mem (D i).one_mem c)⟩
  intro i w hw
  suffices ∀ y, (∀ a, Reduced τ.positiveMap.toLinearMap D i a → t (y*a) = 0) →
      t (y*w) = 0 by
    simpa using this 1 (fun a ha => by rw [one_mul]; exact hf ha)
  clear hf
  induction hw with
  | @single i x _ hx z =>
    intro y hy
    exact centered τ (hc i) hx z y (fun a ha az => hy a (.single ha az))
  | @cons i j x w _ hx z ne _ ih =>
    intro y hy
    rw [← mul_assoc]
    apply ih
    intro a ha
    rw [τ.tracial,← mul_assoc]
    apply centered τ (hc i) hx z
    intro b hb bz
    rw [mul_assoc,τ.tracial a, mul_assoc]
    exact hy _ (.cons hb bz ne ha)

theorem freeClosure (hf : Free τ.positiveMap.toLinearMap D) :
    Free τ.positiveMap.toLinearMap (fun i => BoundedClosure.algebra τ (D i)) := by
  intro i x hx
  apply closed τ D hf (i := i)
  induction hx with
  | single h z => exact .single (Set.mem_univ _) h z
  | cons h z ne _ ih => exact .cons (Set.mem_univ _) h z ne ih

theorem normClose (M : StarSubalgebra ℂ A) {x : A} (hx : x ∈ closure (M : Set A)) :
    x ∈ close τ M :=
  (BoundedClosure.mem τ M).mpr (mem_closure_image
    (traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ)).continuousAt hx)

theorem twice (M : StarSubalgebra ℂ A) {x : A}
    (hx : x ∈ close τ (BoundedClosure.algebra τ M)) : x ∈ close τ M := by
  apply (BoundedClosure.mem τ M).mpr
  apply closure_minimal _ isClosed_closure ((BoundedClosure.mem τ _).mp hx)
  rintro _ ⟨y,hy,rfl⟩
  exact (BoundedClosure.mem τ M).mp hy

end
end Microstates.WickJoint
