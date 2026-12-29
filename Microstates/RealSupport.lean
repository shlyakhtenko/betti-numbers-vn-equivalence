import Microstates.IntegralRows
import Microstates.Rectangular

/-!
# The real group-ring input to Proposition 2.3

The real group-ring representation extends the integral one on relator rows.
Its kernel projection is real and every matrix entry is supported on the
finite union of the supports of the given coefficients.
-/

namespace Microstates.RealSupport

open Complementation Rectangular Reality
open ContinuousLinearMap

noncomputable section
variable {G F I : Type*} [Group G]
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
local notation "HF" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "HI" => PiLp 2 (fun _ : I ↦ GroupHilbert G)

/-- The regular representation extended by real linearity. -/
def evaluate : MonoidAlgebra ℝ G →ₐ[ℝ] Op :=
  MonoidAlgebra.lift ℝ Op G IntegralRows.regular

theorem evaluate_sum (a : MonoidAlgebra ℝ G) :
    evaluate a = ∑ g ∈ a.coeff.support, a.coeff g • leftRegularOperator g :=
  MonoidAlgebra.lift_apply IntegralRows.regular a

theorem evaluate_mem (a : MonoidAlgebra ℝ G) :
    evaluate a ∈ groupVonNeumannAlgebra G := by
  change evaluate a ∈ (groupVonNeumannAlgebra G).toStarSubalgebra
  rw [evaluate_sum]
  refine sum_mem fun g _ => ?_
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact (groupVonNeumannAlgebra G).toStarSubalgebra.smul_mem
    (leftRegularOperator_mem_groupVonNeumann g) _

theorem evaluate_conj (a : MonoidAlgebra ℝ G) (x : GroupHilbert G) :
    evaluate a (conjVec x) = conjVec (evaluate a x) := by
  rw [evaluate_sum, sum_apply, sum_apply, conjVec, conjVec, star_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [smul_apply, smul_apply, star_smul, star_trivial (a.coeff g)]
  rfl

theorem evaluate_coeff (a : MonoidAlgebra ℝ G) (g : G) :
    evaluate a (groupDelta (1 : G)) g = (a.coeff g : ℂ) := by
  classical
  rw [evaluate_sum, sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single g]
  · change (a.coeff g • leftRegular g (groupDelta (1 : G))) g = _
    rw [leftRegular_delta, mul_one]
    simp [groupDelta_eq_single, Complex.real_smul]
  · intro h _ hn
    change (a.coeff h • leftRegular h (groupDelta (1 : G))) g = 0
    rw [leftRegular_delta, mul_one]
    simp [groupDelta_eq_single, hn.symm]
  · intro hg
    simp [Finsupp.notMem_support_iff.mp hg]
    rfl

variable [Fintype F] (A : Matrix I F (MonoidAlgebra ℝ G))

/-- The rectangular operator between the two Hilbert direct sums. -/
def operator : HF →L[ℂ] HI :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ↦ GroupHilbert G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j,
      (evaluate (A i j)).comp (PiLp.proj 2 (fun _ : F ↦ GroupHilbert G) j))

theorem operator_apply (x : HF) (i : I) :
    operator A x i = ∑ j, evaluate (A i j) (x j) := by
  change (∑ j, (evaluate (A i j)).comp (PiLp.proj 2 (fun _ : F ↦ GroupHilbert G) j)) x = _
  rw [sum_apply]
  rfl

theorem entry_operator (i : I) (j : F) : entry (operator A) i j = evaluate (A i j) := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, operator_apply, Fintype.sum_eq_single j, PiLp.single_eq_same]
  intro k hk
  rw [PiLp.single_eq_of_ne _ hk, map_zero]

theorem equivariant : Equivariant (operator A) := by
  apply (equivariant_iff _).mpr
  intro i j
  rw [entry_operator]
  exact evaluate_mem _

theorem invariant_conj (x : HF) (hx : x ∈ (operator A).ker) :
    conjTuple x ∈ (operator A).ker := by
  change operator A x = 0 at hx
  change operator A (conjTuple x) = 0
  apply PiLp.ext
  intro i
  have h : operator A x i = 0 := by rw [hx]; rfl
  rw [operator_apply] at h ⊢
  simp only [conjTuple_apply, evaluate_conj]
  simp only [conjVec, ← star_sum, h, star_zero]
  rfl

theorem realEntries : Kernel.RealEntries (operator A).ker.starProjection := by
  classical
  intro i j g
  rw [Blocks.block_apply]
  exact starProjection_single_im _ (invariant_conj A) j i g

theorem finite_support [Fintype I] : ∃ Y : Finset G, ∀ i j g, g ∉ Y →
    entry (operator A) i j (groupDelta (1 : G)) g = 0 := by
  classical
  refine ⟨Finset.univ.biUnion fun p : I × F ↦ (A p.1 p.2).coeff.support, ?_⟩
  intro i j g hg
  rw [entry_operator, evaluate_coeff]
  have hz : (A i j).coeff g = 0 := Finsupp.notMem_support_iff.mp fun hm =>
    hg (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hm⟩)
  rw [hz, Complex.ofReal_zero]

/-- Extension of scalars and changing the norm of the finite row tuple
leave the kernel of the integral relator equations unchanged. -/
theorem ker_cast (B : Matrix I F (MonoidAlgebra ℤ G)) :
    (operator (B.map (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℝ)))).ker =
      (IntegralRows.operator B).ker := by
  have h (b : MonoidAlgebra ℤ G) :
      evaluate (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℝ) b) = IntegralRows.evaluate b :=
    MonoidAlgebra.lift_mapRingHom_algebraMap IntegralRows.regular b
  have he (x : HF) :
      operator (B.map (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℝ))) x =
        WithLp.toLp 2 (IntegralRows.operator B x) := by
    apply PiLp.ext
    intro i
    rw [operator_apply]
    change _ = IntegralRows.row (B i) x
    simp only [Matrix.map_apply, h, IntegralRows.row_apply]
  apply Submodule.ext
  intro x
  change operator (B.map (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℝ))) x = 0 ↔
    IntegralRows.operator B x = 0
  rw [he]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ congrArg (WithLp.toLp 2) h⟩

end

end Microstates.RealSupport
