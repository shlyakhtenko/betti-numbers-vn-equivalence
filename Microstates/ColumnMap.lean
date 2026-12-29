import Microstates.Polar
import Microstates.Reducing
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Equivariance of the polar isometry of an injective column, as needed in (2.3). -/
namespace Microstates.ColumnMap

open Complementation Reducing ContinuousLinearMap
variable {G F : Type*} [Group G] [Fintype F]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "H" => GroupHilbert G
local notation "Op" => (H →L[ℂ] H)
local notation "Comm" => Set.centralizer (groupStarAlgebra G : Set Op)

def Equivariant (D : H →L[ℂ] W) : Prop :=
  ∀ T ∈ Comm, ∀ x, D (T x) = diag T (D x)

variable {D : GroupHilbert G →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G)}

theorem adjoint_eq (hD : Equivariant D) {T : Op} (hT : T ∈ Comm) (y : W) :
    adjoint D (diag T y) = T (adjoint D y) := by
  apply ext_inner_right ℂ
  intro x
  rw [adjoint_inner_left, inner_diag, ← hD _ (star_mem_comm hT),
    ← adjoint_inner_left, star_eq_adjoint, adjoint_inner_right]

theorem commute_square (hD : Equivariant D) {T : Op} (hT : T ∈ Comm) :
    Commute ((adjoint D).comp D) T := by
  change (adjoint D).comp D * T = T * (adjoint D).comp D
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply, comp_apply, hD _ hT, adjoint_eq hD hT]

/-- The positive factor can be chosen in the bicommutant of the Gram operator. -/
theorem polar_commuting {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (B : E →L[ℂ] V) (hi : Function.Injective B) :
    ∃ (U : E →ₗᵢ[ℂ] V) (S : E →L[ℂ] E), (∀ x, U (S x) = B x) ∧ DenseRange S ∧
      Set.range U = closure (Set.range B) ∧
      ∀ T, Commute ((adjoint B).comp B) T → Commute S T := by
  obtain ⟨U, hu, hd, hr⟩ := Polar.exists_isometry B hi
  refine ⟨U, CFC.sqrt ((adjoint B).comp B), hu, hd, hr, ?_⟩
  intro T hT
  rw [CFC.sqrt_eq_cfc]
  exact hT.cfc_nnreal _

theorem exists_polar (hD : Equivariant D) (hi : Function.Injective D) :
    ∃ U : H →ₗᵢ[ℂ] W, Set.range U = closure (Set.range D) ∧
      ∀ i, (PiLp.proj 2 (fun _ : F => H) i).comp U.toContinuousLinearMap ∈
        groupVonNeumannAlgebra G := by
  obtain ⟨U, S, hU, hd, hr, hs⟩ := polar_commuting D hi
  refine ⟨U, hr, ?_⟩
  intro i
  change _ ∈ (groupVonNeumannAlgebra G : Set Op)
  rw [groupVonNeumannAlgebra_coe]
  intro T hT
  apply ContinuousLinearMap.ext_on (s := Set.range S) (Dense.mono Submodule.subset_span hd)
  rintro _ ⟨x, rfl⟩
  have h := DFunLike.congr_fun (hs T (commute_square hD hT)).eq x
  rw [mul_apply, mul_apply] at h
  change T ((U (S x)) i) = U (T (S x)) i
  rw [← h, hU, hU, hD T hT]
  rfl

end Microstates.ColumnMap
