import Microstates.PermWords
import Microstates.DimensionLower

namespace Microstates.SoficApprox
open Filter Equiv MatrixTuple MicrostateProfile PermParts PermTrace PermError SoficModels
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1000000
variable {A G : Type} [Group G] [DecidableEq G] [CStarAlgebra A]
    {m : ℕ} (φ : A →ₗ[ℂ] ℂ) (u : G →* A) (z : Fin m → G)
    (inv : ∀ g, star (u g) = u g⁻¹) (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)

include inv reg in
theorem models (hG : Sofic.IsSofic G) {R : ℝ} (hR : 1 ≤ R) :
    Approximable φ (CartesianTuple.tuple (fun i => u (z i))) R := by
  intro t
  let δ := t.γ / (t.m + 2 : ℝ)
  have hd : 0 < δ := div_pos t.pos (by positivity)
  have hw := (eventually_all_finite (List.finite_length_le (Fin (m+m)) t.m)).mpr
    (fun w _ => PermWords.estimate φ u z inv reg w 1)
  obtain ⟨s,hs⟩ := hw.exists
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨N,hN,p,hp⟩ := arbitrarily_large hG _ s.finite_toSet hd k
  let y := fun i => P N (p (z i))
  refine ⟨N,hN.le,ofMatrices (coords y) (herm y),?_,?_⟩
  · intro j
    exact (bounded (fun i => p (z i)) j).trans hR
  intro w _ hlen
  have h := hs w hlen N (Nat.zero_lt_of_lt hN) δ hd.le p hp 1
  have he : err (1 : Perm (Fin N)) 1 = 0 := by simp [err]
  rw [hp.unit, he, zero_div, zero_add, map_one, map_one, mul_one, mul_one, linear_apply] at h
  refine h.trans_lt ?_
  calc
    _ < (t.m + 2 : ℝ) * δ := mul_lt_mul_of_pos_right (by
      have : (w.length : ℝ) ≤ t.m := by exact_mod_cast hlen
      linarith) hd
    _ = t.γ := mul_div_cancel₀ _ (by positivity)

include inv reg in
theorem generators (hG : Sofic.IsSofic G) (q : FreeGroup (Fin m) →* G) :
    Approximable φ (DimensionLower.X u q) (Jung.cutoff (DimensionLower.X u q)) :=
  models φ u (DimensionLower.generatorsOf q) inv reg hG
    (le_trans (by norm_num : (1 : ℝ) ≤ 16) (Jung.cutoff_ge _))

end
end Microstates.SoficApprox
