import Microstates.MarkedRoots
import Microstates.RootAgreement
import Microstates.RootMean

namespace Microstates.TreeMean
open scoped unitInterval
open MeasureTheory Examples Set InvariantMean
open scoped ENNReal
variable {Ω G : Type} [MeasurableSpace Ω] [Countable G] [Group G]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ]
    (T : Ω → SimpleGraph G) (ht : ∀ ω, (T ω).IsTree)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))

include ht hm hc in
theorem infinite_mean [Infinite G] (h : Vanishes G) : Nonempty (Mean G) := by
  let p : ℕ → I := fun n => ⟨(1/2 : ℝ)^n,by positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hp (n : ℕ) : 0 < (p n : ℝ) := pow_pos (by norm_num : (0:ℝ) < 1/2) n
  choose r rm rc hb using fun n => MarkedRoots.exists_roots a T ht hm hc h (p n) (hp n)
  exact RootMean.mean (MarkedAction.extend a) r rm rc
    (RootAgreement.agree _ (fun ω => T ω.1) (fun ω => (ht ω.1).connected) r hb)

theorem finite_mean (H : Type) [Group H] [Finite H] : Nonempty (Mean H) := by
  classical
  letI := Fintype.ofFinite H
  have hn : (Fintype.card H : ℝ) ≠ 0 := by positivity
  refine ⟨⟨fun f => (∑ x, f x) / Fintype.card H,?_,?_,?_,?_,?_⟩⟩
  · intro c
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (div_eq_iff hn).mpr (mul_comm _ _)
  · intros
    dsimp only
    rw [Finset.sum_add_distrib,add_div]
  · intros
    dsimp only
    rw [← Finset.mul_sum,mul_div_assoc]
  · intro f _ hf
    exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (by positivity)
  · intro k f _
    dsimp only
    rw [show (∑ x, f (k*x)) = ∑ x, f x from Equiv.sum_comp (Equiv.mulLeft k) f]

end Microstates.TreeMean
