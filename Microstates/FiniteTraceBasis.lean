import Microstates.FiniteConjugacy
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Microstates.FiniteTraceBasis
open CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {C : Type} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (γ : FaithfulTracialState C)
    {I : Type} [Fintype I]

def Expands (e : I → C) : Prop :=
  ∀ x : C, ∑ i, γ.positiveMap (star (e i)*x) • e i = x

theorem exists_basis [FiniteDimensional ℂ C] : ∃ n : ℕ, ∃ e : Fin n → C, Expands γ e := by
  let V := TracePreHilbert C (faithfulTraceOfState γ)
  let L : C ≃ₗ[ℂ] V := tracePreHilbertEquiv (faithfulTraceOfState γ)
  letI : FiniteDimensional ℂ V := L.finiteDimensional
  let b := stdOrthonormalBasis ℂ V
  refine ⟨_,fun i => L.symm (b i),?_⟩
  intro x
  have h := congrArg L.symm (b.sum_repr' (L x))
  rw [map_sum,L.symm_apply_apply] at h
  simp only [map_smul] at h
  exact h

theorem dual {e : I → C} (h : Expands γ e) (x : C) :
    ∑ i, γ.positiveMap (x*e i) • star (e i) = x := by
  have a := congrArg star (h (star x))
  rw [star_sum,star_star] at a
  have hs (z : C) : star (γ.positiveMap z) = γ.positiveMap (star z) :=
    ((faithfulTraceOfState γ).star_preserving z).symm
  simpa only [star_smul,hs,star_mul,star_star] using a

variable {A : Type} [CStarAlgebra A] (u v : C →⋆ₐ[ℂ] A)

def average (e : I → C) (x : A) := ∑ i, v (e i) * x * star (u (e i))

theorem intertwine {e : I → C} (h : Expands γ e) (x : A) (a : C) :
    v a * average u v e x = average u v e x * u a := by
  let c := fun i j => γ.positiveMap (star (e j)*(a*e i))
  have l (i) : v (a * e i) = ∑ j, c i j • v (e j) := by
    simpa only [map_sum,map_smul,c] using (congrArg v (h (a*e i))).symm
  have r (j) : star (u (e j)) * u a = ∑ i, c i j • star (u (e i)) := by
    have p := congrArg u (dual γ h (star (e j)*a))
    simpa only [map_sum,map_smul,map_star,map_mul,mul_assoc,c] using p.symm
  unfold average
  rw [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, c i j • (v (e j) * x * star (u (e i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,← mul_assoc,← map_mul,l]
      simp only [Finset.sum_mul,smul_mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc (v (e j)*x),r]
      simp only [Finset.mul_sum,mul_smul_comm]

end
end Microstates.FiniteTraceBasis
