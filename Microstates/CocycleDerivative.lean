import Microstates.WordCapture

/-! The group part of the derivation of Lemma 5.10. Here s already includes i. -/
namespace Microstates.CocycleDerivative
open FreeComplements Complementation RealCocycle
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [Algebra ℂ A]
    (u : G →* A) (s : A)
local notation "W" => GroupHilbert G

def diagonal (v : W) : A := ∑ᶠ k, v k • (u k * s * u k⁻¹)

theorem supported {v : W} (hv : finite v) :
    Function.HasFiniteSupport (fun k => v k • (u k * s * u k⁻¹)) := by
  apply Set.Finite.subset hv
  intro k hk h
  exact hk (by simp [show v k = 0 from h])

theorem expansion {v : W} (hv : finite v) :
    diagonal u s v = ∑ k ∈ hv.toFinset, v k • (u k * s * u k⁻¹) := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Finset.mem_coe,Set.Finite.mem_toFinset]
  intro h
  exact hk (by simp [show v k = 0 from h])

theorem plus {v w : W} (hv : finite v) (hw : finite w) :
    diagonal u s (v+w) = diagonal u s v + diagonal u s w := by
  rw [diagonal,diagonal,diagonal,← finsum_add_distrib (supported u s hv) (supported u s hw)]
  simp only [lp.coeFn_add,Pi.add_apply,add_smul]

theorem translate (g : G) {v : W} (hv : finite v) :
    diagonal u s (leftRegular g v) * u g = u g * diagonal u s v := by
  unfold diagonal
  rw [finsum_mul' _ _ (supported u s (shift g hv)),mul_finsum' _ _ (supported u s hv),
    ← finsum_comp_equiv (Equiv.mulLeft g)]
  apply finsum_congr
  intro k
  change v (g⁻¹*(g*k)) • (u (g*k) * s * u (g*k)⁻¹) * u g = _
  simp only [inv_mul_cancel_left,mul_inv_rev,map_mul,smul_mul_assoc,mul_smul_comm,mul_assoc,
    ← map_mul u g⁻¹ g,inv_mul_cancel,map_one,mul_one]

theorem skew [StarRing A] [StarModule ℂ A] (hu : ∀ g, star (u g) = u g⁻¹) (hs : star s = -s)
    {v : W} (hv : finite v) (hr : ∀ k, (v k).im = 0) :
    star (diagonal u s v) = -diagonal u s v := by
  rw [expansion u s hv,star_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [star_smul,Complex.star_def,Complex.conj_eq_iff_im.mpr (hr k),star_mul,
    hu,inv_inv,hs,neg_mul,mul_neg,mul_assoc,smul_neg]

def D (c : G → W) (g : G) := diagonal u s (c g) * u g

theorem product {c : G → W} (hc : IsRegularCocycle c) (hf : ∀ g, finite (c g)) (g h : G) :
    D u s c (g*h) = u g * D u s c h + D u s c g * u h := by
  unfold D
  rw [hc,plus u s (hf g) (shift g (hf h)),map_mul,add_mul,← mul_assoc,← mul_assoc,
    translate u s g (hf h),mul_assoc (u g),add_comm]

theorem adjoint [StarRing A] [StarModule ℂ A] (hu : ∀ g, star (u g) = u g⁻¹) (hs : star s = -s)
    {c : G → W} (hc : IsRegularCocycle c) (hf : ∀ g, finite (c g))
    (hr : ∀ g k, (c g k).im = 0) (g : G) :
    D u s c g⁻¹ = star (D u s c g) := by
  have h := product u s hc hf g⁻¹ g
  rw [inv_mul_cancel,show D u s c 1 = 0 by
    rw [D,regularCocycle_one hc,expansion u s RealCocycle.zero]
    simp [show ∀ k, (0 : W) k = 0 from fun _ => rfl]] at h
  have e := congrArg (fun z => z * u g⁻¹) (eq_neg_of_add_eq_zero_left h.symm)
  simp only [D,mul_assoc,← map_mul u g g⁻¹,mul_inv_cancel,map_one,mul_one,neg_mul] at e
  rw [D,D,star_mul,hu,skew u s hu hs (hf g) (hr g),mul_neg]
  exact (neg_eq_iff_eq_neg.mp e.symm)

end
end Microstates.CocycleDerivative
