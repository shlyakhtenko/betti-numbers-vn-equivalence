import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Microstates.MatrixTuple
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Trace

/-! Real and complex traces in the moment calculation of Proposition 4.1. -/
namespace Microstates.ComplexTrace

open MatrixTuple Module
open scoped ComplexStarModule

noncomputable section

variable {n N : ℕ}
abbrev Full (n N : ℕ) := Fin n → Mat N

def incl : Space n N →ₗ[ℝ] Full n N where
  toFun := matrix
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem decompose (x : Full n N) : ∃ a b : Space n N,
    x = incl a + Complex.I • incl b := by
  refine ⟨fun i => ℜ (x i), fun i => ℑ (x i), ?_⟩
  funext i
  exact (realPart_add_I_smul_imaginaryPart (x i)).symm

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ (Space n N))

theorem spans : ⊤ ≤ Submodule.span ℂ (Set.range fun i => incl (b i)) := by
  intro x _
  let U := Submodule.span ℂ (Set.range fun i => incl (b i))
  have hh (v : Space n N) : incl v ∈ U := by
    rw [← b.sum_repr v, map_sum]
    refine Submodule.sum_mem U fun i _ => ?_
    rw [map_smul]
    exact (U.restrictScalars ℝ).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨a,c,rfl⟩ := decompose x
  exact U.add_mem (hh a) (U.smul_mem _ (hh c))

def complexBasis : Basis ι ℂ (Full n N) :=
  basisOfTopLeSpanOfCardEqFinrank _ (spans b) (by
    rw [← finrank_eq_card_basis b, MatrixTuple.finrank]
    simp [Full, Mat, Module.finrank_pi_fintype, finrank_matrix, sq])

theorem complexBasis_apply (i : ι) : complexBasis b i = incl (b i) := by
  simp [complexBasis]

theorem complexBasis_repr (x : Space n N) (i : ι) :
    (complexBasis b).repr (incl x) i = (b.repr x i : ℂ) := by
  classical
  have he : incl x = ∑ j, (b.repr x j : ℂ) • complexBasis b j := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp only [map_smul, complexBasis_apply, Complex.coe_smul]
  rw [he]
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  simp [Finsupp.single_apply]

theorem compare (T : Module.End ℝ (Space n N)) (L : Module.End ℂ (Full n N))
    (h : ∀ x, L (incl x) = incl (T x)) :
    LinearMap.trace ℂ _ L = (LinearMap.trace ℝ _ T : ℂ) := by
  classical
  let a := Module.finBasis ℝ (Space n N)
  rw [LinearMap.trace_eq_matrix_trace ℂ (complexBasis a), LinearMap.trace_eq_matrix_trace ℝ a]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, complexBasis_apply, h,
    complexBasis_repr, Complex.ofReal_sum]

end
end Microstates.ComplexTrace
