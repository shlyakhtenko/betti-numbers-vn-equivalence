import Microstates.TraceDoubling
import Microstates.TraceDomination
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

namespace Microstates.CenterTrace
open TraceDomination CStarAbsorption
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local instance (V : VonNeumannAlgebra H) : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

variable (φ ψ : N.toStarSubalgebra →ₗ[ℂ] ℂ) (hf : ∀ x y, φ (x*y) = φ (y*x))
    (hg : ∀ x y, ψ (x*y) = ψ (y*x)) (pf : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (pg : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hc : ∀ z : N.toStarSubalgebra, z ∈ Subalgebra.center ℂ N.toStarSubalgebra → star z = z → z*z = z → φ z = ψ z)

include pf in
theorem monotone : Monotone (realPart φ) := by
  intro a b h
  change (φ a).re ≤ (φ b).re
  have he := (Complex.nonneg_iff.mp (pf (b-a) (sub_nonneg.mpr h))).1
  rwa [map_sub,Complex.sub_re,sub_nonneg] at he

include hf hg pf pg hc

theorem compare (p : N.toStarSubalgebra) (sp : star p = p) (ep : p*p = p) :
    realPart φ p ≤ realPart ψ p := by
  change (φ p).re ≤ (ψ p).re
  by_contra! h
  let d := (φ p).re - (ψ p).re
  have hd : 0 < d := sub_pos.mpr h
  have step (n : ℕ) : ∃ q : N.toStarSubalgebra, star q = q ∧ q*q = q ∧ (n+1 : ℝ)*d ≤ (φ q).re - (ψ q).re := by
    induction n with
    | zero => exact ⟨p,sp,ep,by simp [d]⟩
    | succ n ih =>
      obtain ⟨q,sq,eq,hq⟩ := ih
      obtain ⟨z,r,hz,sz,ez,sr,er,he⟩ := TraceDoubling.double N q sq eq
      refine ⟨r,sr,er,?_⟩
      rw [he φ hf,he ψ hg,hc z hz sz ez,Complex.sub_re,Complex.sub_re,Complex.add_re,
        Complex.add_re,Nat.cast_succ]
      nlinarith [show 0 ≤ (n:ℝ)*d by positivity]
  obtain ⟨n,hn⟩ := exists_nat_gt ((φ 1).re/d)
  obtain ⟨q,sq,eq,hq⟩ := step n
  have proj : IsStarProjection q := ⟨eq,sq⟩
  have hp : (φ q).re ≤ (φ 1).re := monotone N φ pf proj.le_one
  have hh := (Complex.nonneg_iff.mp (pg q proj.nonneg)).1
  linarith [(div_lt_iff₀ hd).mp hn]

theorem unique : φ = ψ := by
  have same (x : N.toStarSubalgebra) (hx : 0 ≤ x) : φ x = ψ x := by
    have h := TraceStep.extend N _ _ (monotone N φ pf) (monotone N ψ pg)
      (compare N φ ψ hf hg pf pg hc) x hx
    have h' := TraceStep.extend N _ _ (monotone N ψ pg) (monotone N φ pf)
      (compare N ψ φ hg hf pg pf (fun z hz sz ez => (hc z hz sz ez).symm)) x hx
    exact Complex.ext (le_antisymm h h') ((Complex.nonneg_iff.mp (pf x hx)).2.symm.trans
      (Complex.nonneg_iff.mp (pg x hx)).2)
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy,_,e⟩ := CStarAlgebra.exists_sum_four_nonneg x
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,same _ (hy i)]

end Microstates.CenterTrace
