import Microstates.CartesianLap
import Microstates.DifferenceMoments

namespace Microstates.ConjugateLap
open Complementation DifferenceGram DifferenceSpectrum CartesianTuple CommPolynomial
open scoped InnerProductSpace
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] {m : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A) (S : A)

def X := tuple (fun i => u (q (FreeGroup.of i)))
def Y (h : G) := u h * S * u h⁻¹

def operator : AddMonoid.End A where
  toFun := lap (X q u)
  map_zero' := by simp [lap]
  map_add' a b := by
    unfold lap
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    noncomm_ring

theorem step (hu : ∀ g, star (u g) = u g⁻¹) (h : G) :
    operator q u (Y u S h) = ∑ i, (Y u S h + Y u S h -
      Y u S (q (FreeGroup.of i) * h) - Y u S ((q (FreeGroup.of i))⁻¹ * h)) := by
  change lap (X q u) _ = _
  rw [X,CartesianLap.step _ (fun i => by rw [hu,← map_mul,mul_inv_cancel,map_one])
    (fun i => by rw [hu,← map_mul,inv_mul_cancel,map_one])]
  simp only [Y,hu,mul_inv_rev,inv_inv,map_mul,mul_assoc]

theorem base (h : G) [DecidableEq G] :
    ⟪delta (1 : G),delta h⟫_ℂ = if h = 1 then 1 else 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_one,delta,delta,PiLp.single_eq_same,PiLp.single_eq_same,
    groupDelta_inner,groupDelta_eq_single,lp.single_apply]
  by_cases he : h = 1
  · subst h; simp
  simp [he,Ne.symm he]

theorem moment (τ : A →ₗ[ℂ] ℂ) (hu : ∀ g, star (u g) = u g⁻¹)
    (hs : AlgebraAction.covariance (X q u) τ (fun _ : Fin 1 => S))
    (h0 : ∀ h, τ (S * Y u S h) = ⟪delta (1 : G),delta h⟫_ℂ) (k : ℕ) :
    (∫ t, t ^ (k+1) ∂FoxSpectral.law (diff q)) =
      (PolynomialAction.value τ (X q u) (PolynomialAction.powers (poly (m+m)) k)).re := by
  let φ : A →+ ℂ := τ.toAddMonoidHom.comp (AddMonoidHom.mulLeft S)
  rw [CommPolynomial.moment _ _ S hs,
    DifferenceMoments.moment q (operator q u) φ (Y u S) h0 (step q u S hu),
    show Y u S 1 = S by simp [Y]]
  rfl

end
end Microstates.ConjugateLap
