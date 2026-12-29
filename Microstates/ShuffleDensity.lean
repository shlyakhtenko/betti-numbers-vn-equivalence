import Microstates.CopyDensity
import Microstates.RegularExtension
import Microstates.FreeShuffle

namespace Microstates.ShuffleDensity
open CStarAbsorption Complementation StageIdentification CanonicalTrace StageDensity
  StageTests ThreeSteps Filter
open scoped Classical ComplexOrder
noncomputable section
variable {K Q G : Type} [Group K] [Group Q] [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 4200000

theorem near (p : Iso K G) (e : Iso K Q) (θ : Alg Q →⋆ₐ[ℂ] Alg G)
    (ht : ∀ a, (state G).positiveMap (θ a) = groupVectorFunctional a.val)
    (x : Alg Q) (a : Alg K) (ha : p.e a = θ (e.e a))
    {ε : ℝ} (h : dist (column (e.e.symm x)) (column a) < ε / 2) :
    gap (state G) ((update p e).e x) (θ x) < ε := by
  let J := traceHilbertInclusion (faithfulTraceOfState (state G))
  have h₁ : dist (J (p.e (e.e.symm x))) (J (p.e a)) < ε/2 :=
    (distance (state G) p.e p.trace _ _).trans_lt h
  let φ := θ.comp (RegularExtension.asHom e.e)
  have tr : ∀ y, (state G).positiveMap (φ y) = groupVectorFunctional y.val :=
    fun y => (ht _).trans (e.trace y)
  have h₂ := (CopyDensity.gap_eq (state G) φ tr _ _).trans_lt h
  change gap (state G) (θ (e.e (e.e.symm x))) (θ (e.e a)) < ε/2 at h₂
  rw [StarAlgEquiv.apply_symm_apply,← ha] at h₂
  have h₃ : dist (J (p.e a)) (J (θ x)) < ε/2 := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact h₂
  have H := (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₃).trans_eq (add_halves ε))
  unfold J at H
  rw [dist_eq_norm,← map_sub] at H
  exact H

theorem approx (p : ℕ → Iso K G) (e : Iso K Q) (θ : ℕ → Alg Q →⋆ₐ[ℂ] Alg G)
    (ht : ∀ n a, (state G).positiveMap (θ n a) = groupVectorFunctional a.val)
    (hs : ∀ g, ∀ᶠ n in atTop, (p n).e (regular K g).val = θ n (e.e (regular K g).val))
    (x : Alg Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, gap (state G) ((update (p n) e).e x) (θ n x) < ε := by
  obtain ⟨c,h⟩ := (StageDensity.dense K).exists_dist_lt (column (e.e.symm x)) (half_pos he)
  have H : ∀ᶠ n in atTop, ∀ g : c.support,
      (p n).e (regular K g.val).val = θ n (e.e (regular K g.val).val) :=
    eventually_all.mpr fun g => hs g.val
  filter_upwards [H] with n hn
  refine near (p n) e (θ n) (ht n) x (test K c) ?_ h
  change RegularExtension.asHom (p n).e (test K c) = (θ n).comp (RegularExtension.asHom e.e) (test K c)
  simp only [test,eval,Finsupp.sum,map_sum,map_smul]
  exact Finset.sum_congr rfl (fun g hg => congrArg (fun z => c g • z) (hn ⟨g,hg⟩))

end
end Microstates.ShuffleDensity
