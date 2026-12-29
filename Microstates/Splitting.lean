import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The summation after (3.5). The involution on pairs is
(g,h) ↦ (g⁻¹,g⁻¹h), and q is symmetric. -/
namespace Microstates.Splitting

variable {G : Type*} [Group G]

/-- In applications w g h = |c(g)(h)|². The inversion law follows by
taking squared norms in (3.1). No finiteness of G is used. -/
theorem split_sum (F : Finset G) (hF : ∀ g ∈ F, g⁻¹ ∈ F) (w : G → G → ℝ)
    (hw : ∀ g h, w g⁻¹ (g⁻¹ * h) = w g h)
    (q : G → ℝ) (hq : ∀ h, q h⁻¹ = q h)
    (hs : ∀ g ∈ F, Summable (fun h => w g h * q h)) :
    (∑ g ∈ F, ∑' h, w g h * (q h + q (h⁻¹ * g))) =
      2 * ∑' h, (∑ g ∈ F, w g h) * q h := by
  let f := fun g h => w g h * q h
  have he (g h : G) : w g h * q (h⁻¹ * g) = f g⁻¹ (g⁻¹ * h) := by
    unfold f
    rw [hw, ← hq (g⁻¹ * h), mul_inv_rev, inv_inv]
  have hrow : ∀ g ∈ F, (∑' h, w g h * (q h + q (h⁻¹ * g))) =
      (∑' h, f g h) + ∑' h, f g⁻¹ h := by
    intro g hg
    simp only [mul_add, he]
    have h₁ : Summable (f g) := hs g hg
    have h₂ : Summable ((f g⁻¹) ∘ (Equiv.mulLeft g⁻¹)) :=
      (Equiv.mulLeft g⁻¹).summable_iff.mpr (hs _ (hF _ hg))
    exact (h₁.tsum_add h₂).trans
      (congrArg ((∑' h, f g h) + ·) ((Equiv.mulLeft g⁻¹).tsum_eq (f g⁻¹)))
  have hi : (∑ g ∈ F, ∑' h, f g⁻¹ h) = ∑ g ∈ F, ∑' h, f g h := by
    apply Finset.sum_bij (fun g _ => g⁻¹) hF (fun _ _ _ _ h => inv_injective h)
    · exact fun g hg => ⟨g⁻¹, hF g hg, inv_inv g⟩
    · exact fun _ _ => rfl
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, hi, ← two_mul]
  simp only [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (f := f) hs]

end Microstates.Splitting
