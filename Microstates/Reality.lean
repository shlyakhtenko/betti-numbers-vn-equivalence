import Complementation.Operator.GroupHilbert
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Reality of orthogonal projections in Section 2.1

Coordinatewise conjugation preserves the real form of the Hilbert space of regular tuples.
The orthogonal projection onto any conjugation-invariant submodule commutes with it.
Applying this to a vector supported at the identity recovers the real coefficients of
each column of the projection, as used after (2.2).
-/

namespace Microstates.Reality

open Complementation
open scoped ComplexConjugate InnerProductSpace

noncomputable section
variable {G F : Type*}

/-- Complex conjugation of each group coordinate, without inverting the group index. -/
def conjVec (x : GroupHilbert G) : GroupHilbert G := star x

@[simp]
theorem conjVec_apply (x : GroupHilbert G) (g : G) : conjVec x g = conj (x g) := rfl

@[simp]
theorem conjVec_conjVec (x : GroupHilbert G) : conjVec (conjVec x) = x := star_star x

theorem inner_conjVec (x y : GroupHilbert G) :
    ⟪conjVec x, conjVec y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.conj_tsum]
  apply tsum_congr
  intro g
  simp [RCLike.inner_apply]

@[simp]
theorem conjVec_groupDelta (g : G) : conjVec (groupDelta g) = groupDelta g := by
  classical
  apply lp.ext
  funext h
  by_cases he : h = g <;> simp [groupDelta_eq_single, he]

/-- Conjugation on all the rows and group coefficients of a regular tuple. -/
def conjTuple (x : PiLp 2 (fun _ : F => GroupHilbert G)) :
    PiLp 2 (fun _ : F => GroupHilbert G) := WithLp.toLp 2 (fun i ↦ conjVec (x i))

local notation "𝓗" => PiLp 2 (fun _ : F => GroupHilbert G)

@[simp]
theorem conjTuple_apply (x : 𝓗) (i : F) : conjTuple x i = conjVec (x i) := rfl

@[simp]
theorem conjTuple_conjTuple (x : 𝓗) : conjTuple (conjTuple x) = x := by
  ext i : 1
  exact conjVec_conjVec (x i)

theorem conjTuple_sub (x y : 𝓗) : conjTuple (x - y) = conjTuple x - conjTuple y := by
  ext i : 1
  exact star_sub (x i) (y i)

theorem inner_conjTuple [Fintype F] (x y : 𝓗) :
    ⟪conjTuple x, conjTuple y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, conjTuple_apply, inner_conjVec, map_sum]

theorem conjTuple_single [DecidableEq F] (j : F) (g : G) :
    conjTuple (PiLp.single 2 j (groupDelta g) : 𝓗) = PiLp.single 2 j (groupDelta g) := by
  ext i
  by_cases hi : i = j
  · simp [hi]
  · simp [hi, conjVec]

variable [Fintype F] (K : Submodule ℂ (PiLp 2 (fun _ : F => GroupHilbert G)))
  [K.HasOrthogonalProjection]
  (hK : ∀ x ∈ K, conjTuple x ∈ K)

include hK

/-- The conjugate of the closest point in K is the closest point to the conjugate. -/
theorem starProjection_conjTuple (x : 𝓗) :
    K.starProjection (conjTuple x) = conjTuple (K.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hK _ (K.starProjection_apply_mem x))
  intro w hw
  rw [← conjTuple_sub]
  have h := inner_conjTuple (x - K.starProjection x) (conjTuple w)
  rw [conjTuple_conjTuple, K.starProjection_inner_eq_zero x _ (hK w hw), map_zero] at h
  exact h

/-- Every coefficient of the projected column indexed by j is real. -/
theorem starProjection_single_im [Group G] [DecidableEq F] (j i : F) (g : G) :
    (K.starProjection (PiLp.single 2 j (groupDelta (1 : G))) i g).im = 0 := by
  have h := starProjection_conjTuple K hK (PiLp.single 2 j (groupDelta (1 : G)))
  rw [conjTuple_single] at h
  exact Complex.conj_eq_iff_im.mp (congrArg (fun y : 𝓗 ↦ y i g) h.symm)

end
end Microstates.Reality
