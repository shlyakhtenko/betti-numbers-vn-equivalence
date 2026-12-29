import CStarAbsorption.SemicircularHaarUnitary
import CStarAbsorption.SemicircularCutoffOperators

/-! Continuous circle functions of the semicircular Haar unitary. -/
namespace CStarAbsorption
open scoped CStarAlgebra

noncomputable def semicircleIntervalHaarMap : C(SemicircleInterval, UnitAddCircle) :=
  ⟨fun x => semicircleHaarCoordinate x,
    semicircleHaarCoordinate_continuous.comp continuous_subtype_val⟩

noncomputable def haarCircleCalculus (G : Type*) [One G] :
    C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (semicircularComplexCalculus G).comp
    (semicircleIntervalHaarMap.compStarAlgHom' ℂ ℂ)

theorem haarCircleCalculus_fourier (G : Type*) [One G] (n : ℤ) :
    haarCircleCalculus G (fourier n) = semicircularHaarOperator G n := rfl

theorem semicircularHaarOperator_nat_mem_elemental (G : Type*) [One G] (n : ℕ) :
    semicircularHaarOperator G (n : ℤ) ∈
      StarAlgebra.elemental ℂ (semicircularHaarOperator G 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, semicircularHaarOperator_zero]
    exact (StarAlgebra.elemental ℂ (semicircularHaarOperator G 1)).one_mem
  | succ n ih =>
    rw [Nat.cast_succ, semicircularHaarOperator_add]
    exact (StarAlgebra.elemental ℂ (semicircularHaarOperator G 1)).mul_mem ih
      (StarAlgebra.elemental.self_mem ℂ _)

theorem semicircularHaarOperator_mem_elemental (G : Type*) [One G] (n : ℤ) :
    semicircularHaarOperator G n ∈
      StarAlgebra.elemental ℂ (semicircularHaarOperator G 1) := by
  cases n with
  | ofNat n => exact semicircularHaarOperator_nat_mem_elemental G n
  | negSucc n =>
    change semicircularHaarOperator G (-((n + 1 : ℕ) : ℤ)) ∈ _
    rw [semicircularHaarOperator_neg]
    exact star_mem
      (semicircularHaarOperator_nat_mem_elemental G (n + 1))

theorem haarCircleCalculus_continuous (G : Type*) [One G] :
    Continuous (haarCircleCalculus G) := map_continuous (haarCircleCalculus G)

theorem haarCircleCalculus_mem_elemental (G : Type*) [One G] (f : C(UnitAddCircle, ℂ)) :
    haarCircleCalculus G f ∈ StarAlgebra.elemental ℂ (semicircularHaarOperator G 1) := by
  let B := StarAlgebra.elemental ℂ (semicircularHaarOperator G 1)
  let D := B.comap (haarCircleCalculus G)
  have hD : (@fourierSubalgebra (1 : ℝ)) ≤ D := by
    change Algebra.adjoin ℂ (Set.range (@fourier (1 : ℝ))) ≤ D.toSubalgebra
    apply Algebra.adjoin_le
    rintro _ ⟨n, rfl⟩
    change haarCircleCalculus G (fourier n) ∈ B
    rw [haarCircleCalculus_fourier]
    exact semicircularHaarOperator_mem_elemental G n
  have hclosed : IsClosed (D : Set C(UnitAddCircle, ℂ)) :=
    (StarAlgebra.elemental.isClosed ℂ (semicircularHaarOperator G 1)).preimage
      (haarCircleCalculus_continuous G)
  have hf : f ∈ (@fourierSubalgebra (1 : ℝ)).topologicalClosure := by
    rw [fourierSubalgebra_closure_eq_top]
    trivial
  exact (StarSubalgebra.topologicalClosure_minimal hD hclosed) hf

noncomputable def semicircleCircleCutoffComplex (n : ℕ) : C(UnitAddCircle, ℂ) :=
  ⟨fun z => (semicircleCircleCutoff n z : ℂ),
    Complex.continuous_ofReal.comp (semicircleCircleCutoff_continuous n)⟩

theorem haarCircleCalculus_cutoff (G : Type*) [One G] (n : ℕ) :
    haarCircleCalculus G (semicircleCircleCutoffComplex n) = semicircularCutoffOperator G n := rfl

theorem semicircularCutoffOperator_mem_haar_elemental (G : Type*) [One G] (n : ℕ) :
    semicircularCutoffOperator G n ∈
      StarAlgebra.elemental ℂ (semicircularHaarOperator G 1) := by
  rw [← haarCircleCalculus_cutoff]
  exact haarCircleCalculus_mem_elemental G _

end CStarAbsorption
