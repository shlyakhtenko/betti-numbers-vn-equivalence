import Microstates.BrownianRecovery
import Microstates.TimePast
import Microstates.RotationCauchy

namespace Microstates.TimeFuture
open CStarAbsorption FreeProjection TimePast Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : ℝ → I → A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem continuous {V : ℝ → A} (h : ContinuousOn (fun s => J (V s)) (Set.Ici 0)) :
    LossContinuity.TraceContinuous τ.positiveMap.toLinearMap V := by
  intro s hs
  simp_rw [RotationCauchy.sq, map_sub]
  simpa using (((h s hs).tendsto.sub_const (J (V s))).norm.pow 2)

def increments (s t : ℝ) : StarSubalgebra ℂ A :=
  StarAlgebra.adjoin ℂ {x | ∃ r ∈ Set.Icc s t, ∃ i, S r i - S s i = x}

def pair (D : StarSubalgebra ℂ A) (s t : ℝ) : Option Unit → StarSubalgebra ℂ A
  | none => D
  | some _ => increments S s t

omit [PartialOrder A] [StarOrderedRing A] in
theorem mem_inc {s t r : ℝ} (hr : r ∈ Set.Icc s t) (i : I) :
    S r i - S s i ∈ increments S s t :=
  StarAlgebra.subset_adjoin ℂ {x | ∃ b ∈ Set.Icc s t, ∃ j, S b j - S s j = x} ⟨r,hr,i,rfl⟩

theorem generates (D : StarSubalgebra ℂ A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Generates τ.positiveMap.toLinearMap (pair S D s t) (W τ S s) (W τ S t) := by
  have hp := past_le (pair S D s t) (W τ S s)
  have hf := future_le (pair S D s t) (W τ S s) ()
  constructor
  · apply StarAlgebra.adjoin_le
    rintro x ⟨_|u,hx⟩
    · exact TimePast.mono τ S hst hx
    · have hi : increments S s t ≤ W τ S t := by
        apply StarAlgebra.adjoin_le
        rintro y ⟨r,hr,i,rfl⟩
        exact sub_mem (TimePast.mem τ S (hs.trans hr.1) hr.2 i) (TimePast.mem τ S hs hst i)
      exact hi hx
  · have hr : raw S t ≤ tests (pair S D s t) (W τ S s) := by
      apply StarAlgebra.adjoin_le
      rintro x ⟨r,h0,ht,i,rfl⟩
      rcases le_total r s with he|he
      · exact hp (TimePast.mem τ S h0 he i)
      · have hi := hf (mem_inc S (show r ∈ Set.Icc s t from ⟨he,ht⟩) i)
        exact (sub_add_cancel (S r i) (S s i)) ▸
          add_mem hi (hp (TimePast.mem τ S hs le_rfl i))
    intro x hx ε he
    obtain ⟨z,hz,hd⟩ := hx (Real.sqrt ε) (Real.sqrt_pos.mpr he)
    refine ⟨z,hr hz,?_⟩
    rw [RotationCauchy.sq]
    have h := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [Real.sq_sqrt he.le] at h
    rw [map_sub, norm_sub_rev]
    simpa only [ThreeSteps.gap,map_sub] using h

end
end Microstates.TimeFuture
