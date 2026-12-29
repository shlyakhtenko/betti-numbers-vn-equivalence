import CStarAbsorption.ExtensionStrongConvergence
import CStarAbsorption.SpatialBicommutant

/-! Recovering the semicircular generator from its Haar unitary by strong limits. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem strong_limit_mem_operatorBicommutant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H)
    (hT : ∀ n, T n ∈ B) (hlim : ∀ ξ, Tendsto (fun n => T n ξ) atTop (𝓝 (S ξ))) :
    S ∈ operatorBicommutant B := by
  change S ∈ (operatorBicommutant B : Set (H →L[ℂ] H))
  rw [operatorBicommutant_coe]
  intro R hR
  apply ContinuousLinearMap.ext
  intro ξ
  change R (S ξ) = S (R ξ)
  have h1 := R.continuous.continuousAt.tendsto.comp (hlim ξ)
  have he (n : ℕ) : T n (R ξ) = R (T n ξ) :=
    congrArg (fun A : H →L[ℂ] H => A ξ) (hR (T n) (hT n))
  have h2 := hlim (R ξ)
  simp_rw [he] at h2
  exact tendsto_nhds_unique h1 h2

theorem semicircularOperator_mem_haar_bicommutant (G : Type) [Group G] :
    semicircularOperator G ∈
      operatorBicommutant (StarAlgebra.elemental ℂ (semicircularHaarOperator G 1)) :=
  strong_limit_mem_operatorBicommutant _ (semicircularCutoffOperator G) _
    (semicircularCutoffOperator_mem_haar_elemental G)
    (semicircularCutoffOperator_strong_tendsto G)

theorem operatorBicommutant_le_of_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) (V : VonNeumannAlgebra H)
    (h : B ≤ V.toStarSubalgebra) : operatorBicommutant B ≤ V := by
  change (operatorBicommutant B : Set (H →L[ℂ] H)) ⊆ (V : Set (H →L[ℂ] H))
  rw [operatorBicommutant_coe, ← V.centralizer_centralizer]
  exact Set.centralizer_subset (Set.centralizer_subset h)

theorem operatorBicommutant_isClosed {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : StarSubalgebra ℂ (H →L[ℂ] H)) :
    IsClosed (operatorBicommutant B : Set (H →L[ℂ] H)) := by
  rw [operatorBicommutant_coe]
  exact Set.isClosed_centralizer _

theorem semicircularHaarOperator_one_mem_semicircular_elemental (G : Type) [Group G] :
    semicircularHaarOperator G 1 ∈ StarAlgebra.elemental ℂ (semicircularOperator G) :=
  (semicircularComplexEquiv G
    ((semicircleHaarCharacter 1).restrict (Set.Icc (-2 : ℝ) 2))).property

theorem semicircularHaar_bicommutant_eq (G : Type) [Group G] :
    operatorBicommutant (StarAlgebra.elemental ℂ (semicircularHaarOperator G 1)) =
      operatorBicommutant (StarAlgebra.elemental ℂ (semicircularOperator G)) := by
  apply le_antisymm
  · apply operatorBicommutant_le_of_le
    apply StarAlgebra.elemental.le_of_mem
      (operatorBicommutant_isClosed (StarAlgebra.elemental ℂ (semicircularOperator G)))
    change semicircularHaarOperator G 1 ∈
      (operatorBicommutant (StarAlgebra.elemental ℂ (semicircularOperator G)) :
        Set (ListHilbert G →L[ℂ] ListHilbert G))
    rw [operatorBicommutant_coe]
    exact Set.subset_centralizer_centralizer
      (semicircularHaarOperator_one_mem_semicircular_elemental G)
  · apply operatorBicommutant_le_of_le
    exact StarAlgebra.elemental.le_of_mem
      (operatorBicommutant_isClosed (StarAlgebra.elemental ℂ (semicircularHaarOperator G 1)))
      (semicircularOperator_mem_haar_bicommutant G)

end CStarAbsorption
