import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Microstates.TimeVectors
open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace
noncomputable section
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

abbrev Time := Lp ℝ 2 (volume : Measure ℝ)
def seg (a b : ℝ) : Time :=
  indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b)) measure_Ioc_lt_top.ne (1 : ℝ)

theorem pairing (a b c d : ℝ) :
    ⟪seg a b,seg c d⟫_ℝ = max (min b d - max a c) 0 := by
  rw [seg,seg,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
    Set.Ioc_inter_Ioc,Real.volume_real_Ioc]

theorem square {a b : ℝ} (h : a ≤ b) : ‖seg a b‖^2 = b-a := by
  rw [← real_inner_self_eq_norm_sq,pairing,min_self,max_self,max_eq_left (sub_nonneg.mpr h)]

theorem split {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    seg a c = seg a b + seg b c := by
  have e : Set.Ioc a b ∪ Set.Ioc b c = Set.Ioc a c := Set.Ioc_union_Ioc_eq_Ioc h k
  have dis : Disjoint (Set.Ioc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
  unfold seg
  simpa only [e] using indicatorConstLp_disjoint_union (p := 2) (μ := (volume : Measure ℝ))
    measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne dis (1 : ℝ)

theorem count {s : Set Time} (h : Orthonormal ℝ ((↑) : s → Time)) : s.Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  refine isDiscrete_iff_forall_exists_isOpen.mpr fun x hx => ?_
  refine ⟨{y | ⟪x,y⟫_ℝ ≠ 0}, isOpen_ne_fun (continuous_const.inner continuous_id)
    continuous_const,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hs⟩
    by_contra ne
    exact hy (h.inner_eq_zero (show (⟨x,hx⟩ : s) ≠ ⟨y,hs⟩ from
      fun e => ne (congrArg Subtype.val e.symm)))
  intro hy
  change y = x at hy
  subst y
  exact ⟨by change ⟪x,x⟫_ℝ ≠ 0; rw [real_inner_self_eq_norm_sq,
    show ‖x‖ = 1 from h.norm_eq_one ⟨x,hx⟩]; norm_num, hx⟩

theorem basis : ∃ (s : Set Time) (b : HilbertBasis s ℝ Time) (j : s),
    Countable s ∧ b j = seg 0 1 := by
  have h : Orthonormal ℝ ((↑) : ({seg 0 1} : Set Time) → Time) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain rfl : x = seg 0 1 := hx
      change ‖seg 0 1‖ = 1
      nlinarith [square (show (0:ℝ) ≤ 1 by norm_num),norm_nonneg (seg 0 1)]
    · intro i j ne
      exact (ne (Subsingleton.elim _ _)).elim
  obtain ⟨s,b,inc,e⟩ := h.exists_hilbertBasis_extension
  have ho := b.orthonormal
  rw [e] at ho
  exact ⟨s,b,⟨_,inc (Set.mem_singleton _)⟩,count ho,by rw [e]⟩

end
end Microstates.TimeVectors
