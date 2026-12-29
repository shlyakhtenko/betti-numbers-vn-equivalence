import Microstates.MomentClosure
import CStarAbsorption.TraceRightMultiplication

namespace Microstates.BoundedClosure
open CStarAbsorption MomentClosure ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "H" => TraceHilbert (faithfulTraceOfState τ)

theorem mem {x : A} : x ∈ close τ S ↔ J x ∈ closure (J '' (S : Set A)) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨a,ha,hg⟩ := h ε he
    refine ⟨J a,⟨a,ha,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm,← map_sub]; exact hg
  · intro h ε he
    obtain ⟨_,⟨a,ha,rfl⟩,hg⟩ := h ε he
    rw [dist_comm,dist_eq_norm,← map_sub] at hg
    exact ⟨a,ha,hg⟩

theorem inc {x : A} (hx : x ∈ S) : x ∈ close τ S :=
  (mem τ S).mpr (subset_closure ⟨x,hx,rfl⟩)

theorem transfer (T : H →L[ℂ] H) {x : A} (hx : x ∈ close τ S)
    (h : ∀ a ∈ S, T (J a) ∈ closure (J '' (S : Set A))) :
    T (J x) ∈ closure (J '' (S : Set A)) := by
  apply closure_minimal (t := T ⁻¹' closure (J '' (S : Set A))) _ (isClosed_closure.preimage T.continuous)
    ((mem τ S).mp hx)
  rintro _ ⟨a,ha,rfl⟩
  exact h a ha

theorem mul {x y : A} (hx : x ∈ close τ S) (hy : y ∈ close τ S) :
    x*y ∈ close τ S := by
  rw [mem,← traceHilbertRight_inclusion]
  apply transfer τ S _ hx
  intro a ha
  rw [traceHilbertRight_inclusion,← traceHilbertLeft_inclusion]
  apply transfer τ S _ hy
  intro b hb
  rw [traceHilbertLeft_inclusion]
  exact subset_closure ⟨a*b,S.mul_mem ha hb,rfl⟩

def algebra : StarSubalgebra ℂ A where
  carrier := close τ S
  algebraMap_mem' c := inc τ S (S.algebraMap_mem c)
  add_mem' := by
    intro x y hx hy ε he
    obtain ⟨a,ha,ga⟩ := hx _ (half_pos he)
    obtain ⟨b,hb,gb⟩ := hy _ (half_pos he)
    refine ⟨a+b,S.add_mem ha hb,?_⟩
    rw [gap,add_sub_add_comm,map_add]
    exact (norm_add_le _ _).trans_lt ((add_lt_add ga gb).trans_eq (add_halves ε))
  mul_mem' := mul τ S
  star_mem' := by
    intro x hx ε he
    obtain ⟨a,ha,ga⟩ := hx ε he
    refine ⟨star a,S.star_mem' ha,?_⟩
    rw [gap,← star_sub]
    unfold gap at ga
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner,star_star] at ga ⊢
    change Real.sqrt (τ.positiveMap ((a-x)*star (a-x))).re < ε
    rw [τ.tracial]; exact ga

end
end Microstates.BoundedClosure
