import Microstates.SemicirclePhase

namespace Microstates.WeightedArcs
open MeasureTheory CStarAbsorption
noncomputable section
open scoped Classical
variable {I : Type} (w : I → ℝ)

def tile (a : I → ℝ) (i : I) := Set.Ioc (a i) (a i + w i)

theorem layout (hw : ∀ i, 0 < w i) (s : Finset I) :
    ∃ a : I → ℝ, (∀ i ∈ s, 0 ≤ a i ∧ a i + w i ≤ ∑ j ∈ s, w j) ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) (∑ j ∈ s, w j), ∃! i, i ∈ s ∧ x ∈ tile w a i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨a,b,c⟩ := ih
    let m := ∑ j ∈ s, w j
    have hm : 0 ≤ m := Finset.sum_nonneg fun j _ => (hw j).le
    let d := Function.update a i m
    have di : d i = m := Function.update_self ..
    have dj (j : I) (hj : j ∈ s) : d j = a j :=
      Function.update_of_ne (show j ≠ i from by rintro rfl; contradiction) _ _
    rw [Finset.sum_insert hi,add_comm]
    refine ⟨d,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [di]; exact ⟨hm,le_rfl⟩
      · rw [dj j h]
        exact ⟨(b j h).1,(b j h).2.trans (le_add_of_nonneg_right (hw i).le)⟩
    · intro x hx
      by_cases e : x ≤ m
      · obtain ⟨j,⟨hj,hxj⟩,uniq⟩ := c x ⟨hx.1,e⟩
        refine ⟨j,⟨Finset.mem_insert_of_mem hj,?_⟩,?_⟩
        · simpa only [tile,dj j hj] using hxj
        · rintro k ⟨hk,hk'⟩
          rcases Finset.mem_insert.mp hk with rfl | h
          · exact ((not_lt.mpr e) (di ▸ hk'.1)).elim
          · exact uniq k ⟨h,by simpa only [tile,dj k h] using hk'⟩
      · refine ⟨i,⟨Finset.mem_insert_self ..,?_⟩,?_⟩
        · rw [tile,di]; exact ⟨lt_of_not_ge e,hx.2⟩
        · rintro k ⟨hk,hk'⟩
          rcases Finset.mem_insert.mp hk with rfl | h
          · rfl
          · have z := hk'.2
            rw [dj k h] at z
            exact (e (z.trans (b k h).2)).elim

def coord (z : UnitAddCircle) := (AddCircle.equivIoc 1 0 z).val

theorem partition [Fintype I] (hw : ∀ i, 0 < w i) (total : ∑ i, w i = 1) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i ∧ a i + w i ≤ 1) ∧
      ∀ z, ∃! i, coord z ∈ tile w a i := by
  obtain ⟨a,b,c⟩ := layout w hw Finset.univ
  simp only [total,Finset.mem_univ,true_and,forall_const] at b c
  exact ⟨a,b,fun z => c _ (by simpa [coord] using (AddCircle.equivIoc 1 0 z).property)⟩

theorem integrate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1)
    (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ z : UnitAddCircle, (Set.Ioc a (a+b)).indicator
      (fun t => f ((t-a)/b)) (coord z)) = b • ∫ t, f t ∂uniformUnitInterval := by
  let g := (Set.Ioc a (a+b)).indicator (fun t => f ((t-a)/b))
  have hg : Measurable g := (hf.comp (by fun_prop : Measurable
    (fun t : ℝ => (t-a)/b))).indicator measurableSet_Ioc
  have h : (∫ z : UnitAddCircle, g (coord z)) = ∫ t, g t ∂uniformUnitInterval := by
    rw [← SemicirclePhase.uniform.map_eq,integral_map
      SemicirclePhase.uniform.measurable.aemeasurable hg.aestronglyMeasurable]
    rfl
  have sub : Set.Ioc a (a+b) ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc ha hab
  refine h.trans ?_
  unfold g uniformUnitInterval
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset sub,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hb.le),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right (fun t => f (t/b)) a,
    intervalIntegral.integral_comp_div f hb.ne']
  simp [hb.ne']

end
end Microstates.WeightedArcs
