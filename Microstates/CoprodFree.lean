import Microstates.CoprodHead
import Microstates.AlternatingTrace
import Microstates.RegularBase
import Microstates.FreeConjugation

namespace Microstates.CoprodFree
open Monoid CoprodHead FreeConjugation CStarAbsorption WordAAP CanonicalTrace Complementation
open scoped ComplexOrder
noncomputable section
universe u
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {G L : Type u} [Group G] [Group L] (τ : FaithfulTracialState A)
    (v : Coprod G L →* unitary A) (B : Option Unit → StarSubalgebra ℂ A)
local notation "t" => (τ.positiveMap)
local notation "U" => (fun g => (v g : A))

theorem test (hd : ∀ i, denseIn τ (v.comp (letter i)) (B i))
    (hv : ∀ g, g ≠ 1 → t (U g) = 0) :
    Free (τ.positiveMap.toLinearMap) B := by
  have mul (g h : Coprod G L) : U (g*h) = U g * U h :=
    congrArg Subtype.val (map_mul v g h)
  have step (i : Option Unit) (a : side G L i) (ha : a ≠ 1) (g : Coprod G L)
      (hg : color g⁻¹ ≠ some i) : color (g * letter i a)⁻¹ = some i := by
    rw [mul_inv_rev,← map_inv]
    exact shift _ _ (inv_ne_one.mpr ha) _ hg
  have tr (i : Option Unit) (a : side G L i) (ha : a ≠ 1) :
      t ((v.comp (letter i)) a).val = 0 := by
    apply hv
    intro e
    have h := shift i a ha 1 (by rw [CoprodHead.one]; simp)
    rw [mul_one,e,CoprodHead.one] at h
    contradiction
  have aux {i x} (h : Reduced τ.positiveMap.toLinearMap B i x) :
      ∀ g, color g⁻¹ ≠ some i → t (U g * x) = 0 := by
    induction h with
    | @single i x hx tx =>
      intro g hg
      refine AlternatingTrace.centered τ _ (hd i) hx tx (tr i) _ ?_
      intro a ha
      change t (U g * U (letter i a)) = 0
      rw [← mul]
      apply hv
      intro e
      have hh := step i a ha g hg
      rw [e,inv_one,CoprodHead.one] at hh
      contradiction
    | @cons i j x y hx tx hij _ ih =>
      intro g hg
      rw [← mul_assoc,τ.tracial,← mul_assoc]
      refine AlternatingTrace.centered τ _ (hd i) hx tx (tr i) _ ?_
      intro a ha
      change t (y * U g * U (letter i a)) = 0
      rw [mul_assoc,← mul,τ.tracial]
      exact ih _ (by rw [step i a ha g hg]; exact fun e => hij (Option.some.inj e))
  intro i x h
  have e := aux h 1 (by rw [inv_one,CoprodHead.one]; simp)
  change t ((v 1).val * x) = 0 at e
  rw [map_one] at e
  change t (1 * x) = 0 at e
  rw [one_mul] at e
  exact e

local instance {D : Type*} [Group D] (W : VonNeumannAlgebra (GroupHilbert D)) :
    IsClosed (W.toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) := vonNeumann_norm_isClosed W
local instance {D : Type*} [Group D] (W : VonNeumannAlgebra (GroupHilbert D)) :
    StarOrderedRing W.toStarSubalgebra := vonNeumannStarOrderedRing W

def factors (G L : Type u) [Group G] [Group L] (i : Option Unit) :=
  RegularBase.part ((regular (Coprod G L)).comp (letter i))

theorem free (G L : Type u) [Group G] [Group L] :
    Free (state (Coprod G L)).positiveMap.toLinearMap (factors G L) :=
  test (state (Coprod G L)) (regular (Coprod G L)) (factors G L)
    (fun _ => RingDensity.dense _) (fun _ h => groupVectorFunctional_regular_of_ne h)

end
end Microstates.CoprodFree
