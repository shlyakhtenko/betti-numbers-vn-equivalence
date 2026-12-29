import Microstates.SummandFree
import Microstates.MomentClosure

namespace Microstates.ClosedSeparation
open CStarAbsorption CornerWord SummandFree MomentClosure
open scoped ComplexOrder
variable {A M I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra M] {τ : FaithfulTracialState A} {P : StarSubalgebra ℂ A}
    {f : I → M →ₗ[ℂ] A} {k : I}

theorem extend (hf : Free τ (compressed P f k))
    (hw : τ.positiveMap (f k 1) ≠ 0) (he : f k 1 * f k 1 = f k 1) :
    Free τ (fun i => close τ (compressed P f k i)) := by
  apply MomentClosure.extend τ hf
  intro i
  refine ⟨f k 1,hw,?_⟩
  cases i
  · rintro _ ⟨a,ha,rfl⟩ c
    refine ⟨a - c • (1 : A), (rest P f k).sub_mem ha
      ((rest P f k).smul_mem (rest P f k).one_mem c),?_⟩
    rw [mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,he]
  · rintro _ ⟨a,rfl⟩ c
    exact ⟨a - c • (1 : M),by rw [map_sub,map_smul]⟩

end Microstates.ClosedSeparation
