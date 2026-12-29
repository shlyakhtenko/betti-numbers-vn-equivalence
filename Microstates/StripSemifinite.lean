import Microstates.StripWeight

namespace Microstates.StripSemifinite
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  ContinuousLinearMap VectorWeight StripWeight
open scoped InnerProductSpace ENNReal Classical
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
set_option maxHeartbeats 600000

theorem semifinite {T : Op} (ht : T ∈ algebra a) (hp : 0 ≤ T) :
    trace a b T = ⨆ U : {x : Op // x ∈ algebra a ∧ 0 ≤ x ∧ x ≤ T ∧ trace a b x < ⊤},
      trace a b U.val := by
  apply le_antisymm
  · apply iSup_le
    intro n
    let p := diag a (b.meas n)
    have he : IsStarProjection p := projection a _
    have hc : Commute p T := by
      unfold p
      rw [StripCrossed.central]
      exact constant a _ ht
    have hm : p ∈ algebra a := event a _
    have h : 0 ≤ p*T*p := by
      simpa only [he.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hp p
    have hf : trace a b (p*T*p) < ⊤ := by
      rw [StripWeight.finite a b ht hp]
      exact ENNReal.ofReal_lt_top
    exact le_iSup_of_le ⟨p*T*p,mul_mem (mul_mem hm ht) hm,h,compression hp he hc,hf⟩
      (StripWeight.finite a b ht hp n).ge
  · exact iSup_le fun U => order _ U.property.2.2.1

theorem diagonal {s : Set Ω} (hs : MeasurableSet s) :
    trace a b (diag a hs) = a.μ s := by
  have hm : Monotone (fun n => s ∩ b.S n) :=
    fun _ _ h => Set.inter_subset_inter_right _ (b.mono h)
  have he : (⋃ n, s ∩ b.S n) = s := by
    ext w
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.1,fun h => (b.cover w).imp fun _ e => ⟨h,e⟩⟩
  have hu := hm.measure_iUnion (μ := a.μ)
  rw [he] at hu
  refine Eq.trans ?_ hu.symm
  apply iSup_congr
  intro n
  rw [value,vector,diag_vac,vac,vac,lp.inner_single_left,lp.single_apply_self,
    StripVector.pair_cut,Complex.ofReal_re,Measure.real,ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (b.finite n) (measure_mono Set.inter_subset_right))]

theorem unit : trace a b (diag a (a.meas 1)) = 1 :=
  (diagonal a b _).trans (a.mass _)

theorem overlap (g : G) :
    trace a b (diag a (a.meas 1)*(left a g*diag a (a.meas 1)*star (left a g))) =
      ENNReal.ofReal (a.q g) := by
  rw [subgraph,StripRegular.inter,diagonal,Set.inter_comm,← a.inv g,Data.q,Measure.real,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (a.finite 1) (measure_mono Set.inter_subset_right))]

end
end Microstates.StripSemifinite
