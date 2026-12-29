import Microstates.CopyDensity
import Microstates.CornerGroupClosure

namespace Microstates.RowClosure
open CStarAbsorption Complementation StageIdentification CanonicalTrace
  WordAAP StageTests ThreeSteps CornerRepresentation CornerGroupClosure
open scoped ComplexOrder Classical
noncomputable section
variable {G H A M : Type} [Group G] [Group H] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  (τ : FaithfulTracialState A)

theorem scaled (μ : FaithfulTracialState M) (f : M →ₗ[ℂ] A) (w : ℂ)
    (hm : ∀ x y, f (x*y) = f x * f y) (hs : ∀ x, f (star x) = star (f x))
    (ht : ∀ x, τ.positiveMap (f x) = w * μ.positiveMap x) (a b : M) :
    gap τ (f a) (f b) = Real.sqrt w.re * gap μ a b := by
  rw [gap,gap,← map_sub f]
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  change Real.sqrt (τ.positiveMap (star (f (a-b)) * f (a-b))).re =
    _ * Real.sqrt (μ.positiveMap (star (a-b) * (a-b))).re
  have hz : 0 ≤ μ.positiveMap (star (a-b)*(a-b)) := by
    simpa using μ.positiveMap.monotone (star_mul_self_nonneg (a-b))
  rw [← hs,← hm,ht,Complex.mul_re,← (Complex.nonneg_iff.mp hz).2,mul_zero,sub_zero,
    Real.sqrt_mul' _ (Complex.nonneg_iff.mp hz).1]

local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 1400000
theorem contains {p : A} (r : Rep (G := H) p) (f : Alg G →ₗ[ℂ] A) (w : ℂ)
    (hm : ∀ x y, f (x*y) = f x * f y) (hs : ∀ x, f (star x) = star (f x))
    (ht : ∀ x, τ.positiveMap (f x) = w * (state G).positiveMap x)
    (incl : G → H) (hi : ∀ g, r.val (incl g) = f (regular G g).val) :
    Set.range f ⊆ space τ r := by
  rintro _ ⟨a,rfl⟩ ε he
  have h : 0 < Real.sqrt w.re + 1 := by positivity
  obtain ⟨c,hc⟩ := RegularBase.total G a (Set.mem_univ _) _ (div_pos he h)
  refine ⟨f (eval (regular G) c),?_,?_⟩
  · change _ ∈ Submodule.span ℂ (Set.range r.val)
    simp only [eval,Finsupp.sum,map_sum,map_smul]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨incl g,hi g⟩)
  · rw [scaled τ (state G) f w hm hs ht]
    have hn : 0 ≤ gap (state G) (eval (regular G) c) a := norm_nonneg _
    nlinarith [(lt_div_iff₀ h).mp hc]

end
end Microstates.RowClosure
