import Microstates.StripCrossed
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

namespace Microstates.StripTotal
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  StripProjection StripVector ContinuousLinearMap
open scoped InnerProductSpace Classical
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
local notation "H" => Lp ℂ 2 a.μ
local notation "Op" => (Hilb a →L[ℂ] Hilb a)

theorem indicators {x : H} (h : ∀ (s : Set Ω) (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤),
    ⟪vec hs fs,x⟫_ℂ = 0) : x = 0 := by
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := a.μ)).symm
  apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero x (by norm_num) (by norm_num)
  · exact fun s _ hs => integrableOn_Lp_of_measure_ne_top x (by norm_num) hs.ne
  intro s hs fs
  rw [← L2.inner_indicatorConstLp_one hs fs.ne]
  exact h s hs fs.ne

theorem total {x : H} (h : ∀ (n : ℕ) (s : Set Ω) (hs : MeasurableSet s),
    ⟪cut a.μ hs (vec (b.meas n) (b.finite n)),x⟫_ℂ = 0) : x = 0 := by
  have e (n : ℕ) : cut a.μ (b.meas n) x = 0 := by
    apply indicators
    intro s hs fs
    rw [← adjoint_inner_left,← star_eq_adjoint,StripProjection.adj,project]
    have t := h n s hs
    rw [project] at t
    convert t using 2
    congr 1
    exact Set.inter_comm _ _
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun n => apply_ae (b.meas n) x)] with w hw
  obtain ⟨n,hn⟩ := b.cover w
  specialize hw n
  rw [e,Set.indicator_of_mem hn] at hw
  exact hw.symm

theorem translate (g : G) (x : H) :
    left a g (vac a x) = lp.single 2 g x := by
  apply lp.ext
  funext k
  rw [left_apply]
  by_cases e : k = g
  · subst k
    rw [inv_mul_cancel,first,lp.single_apply_self]
  · rw [StripMirror.zero _ _ (mt inv_mul_eq_one.mp (Ne.symm e)),lp.single_apply_ne _ _ _ e]

theorem cyclic {x : Hilb a} (h : ∀ n, ∀ T ∈ algebra a, ⟪T (vector a b n),x⟫_ℂ = 0) :
    x = 0 := by
  apply lp.ext
  funext g
  change x g = 0
  apply total a b
  intro n s hs
  have e := h n _ (mul_mem (group a g) (event a hs))
  rw [mul_apply,vector,diag_vac,translate,lp.inner_single_left] at e
  exact e

end
end Microstates.StripTotal
