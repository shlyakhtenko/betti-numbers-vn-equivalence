import Microstates.StripInclusion
import Microstates.StripLimit

namespace Microstates.StripOverlap
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  Complementation FibreSpatial ContinuousLinearMap StripVector Filter
open scoped InnerProductSpace Classical Topology
noncomputable section
variable {Ω G I : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
local notation "B" => (GroupHilbert G →L[ℂ] GroupHilbert G)
set_option maxHeartbeats 800000

def integrate (T : Op) := limUnder atTop (fun n => ⟪vector a b n,T (vector a b n)⟫_ℂ)

theorem sandwich {s : Set Ω} (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤)
    {x y : Op} (hx : x ∈ algebra a) (hy : y ∈ algebra a) :
    Tendsto (fun n => ⟪vector a b n,(x*diag a hs*y) (vector a b n)⟫_ℂ) atTop
      (𝓝 ⟪vac a (vec hs fs),(y*x) (vac a (vec hs fs))⟫_ℂ) := by
  have h := StripLimit.converge a b hs fs
  refine (h.inner (((y*x).continuous.tendsto _).comp h)).congr (fun n => ?_)
  have he := cycle a b n (mul_mem (event a hs) hy) (mul_mem hx (event a hs))
  have hd := (projection a hs).isSelfAdjoint.star_eq
  have hk := (projection a hs).isIdempotentElem.eq
  simp only [Function.comp_apply]
  have e : ∀ v w, ⟪diag a hs v,w⟫_ℂ = ⟪v,diag a hs w⟫_ℂ := by
    intro v w
    rw [← adjoint_inner_left,← star_eq_adjoint,hd]
  rw [e,mul_apply]
  simp only [mul_apply] at he
  rw [he,← mul_apply (diag a hs),hk]
  rfl

theorem compressed {s : Set Ω} (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤)
    {x y : Op} (hx : x ∈ algebra a) (hy : y ∈ algebra a) :
    integrate a b (x*diag a hs*y) =
      ⟪vac a (vec hs fs),(y*x) (vac a (vec hs fs))⟫_ℂ :=
  (sandwich a b hs fs hx hy).limUnder_eq

variable (e : Lp ℂ 2 a.μ ≃ₗᵢ[ℂ] GroupHilbert I)

theorem event_trace {T : B} (ht : T ∈ groupVonNeumannAlgebra G)
    {s : Set Ω} (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤) :
    integrate a b (amplify G e T * diag a hs) = (a.μ.real s : ℂ) * groupVectorFunctional T := by
  have h := compressed a b hs fs (StripInclusion.belongs a e ht) (one_mem (algebra a))
  rw [mul_one,one_mul,StripInclusion.coefficient,pair,Set.inter_self,mul_comm] at h
  exact h

theorem overlap {T : B} (ht : T ∈ groupVonNeumannAlgebra G) (g : G) :
    integrate a b (amplify G e T * diag a (a.meas 1)*left a g*diag a (a.meas 1)*star (left a g)) =
      (a.q g : ℂ)*groupVectorFunctional T := by
  rw [mul_assoc _ _ (star _),mul_assoc _ (left a g),← mul_assoc (left a g),subgraph,
    mul_assoc,StripRegular.inter,event_trace a b e ht _
      (ne_top_of_le_ne_top (a.finite 1) (measure_mono Set.inter_subset_left)),
    Set.inter_comm,← a.inv g]
  rfl

end
end Microstates.StripOverlap
