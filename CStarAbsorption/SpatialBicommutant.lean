import CStarAbsorption.CyclicComparison
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Spatial transport of commutants and bicommutants -/
namespace CStarAbsorption

theorem mulEquiv_image_centralizer {M N : Type*} [Mul M] [Mul N]
    (e : M ≃* N) (S : Set M) :
    e '' Set.centralizer S = Set.centralizer (e '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ z ⟨a, ha, rfl⟩
    exact (map_mul e a x).symm.trans ((congrArg e (hx a ha)).trans (map_mul e x a))
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    intro a ha
    apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using hy (e a) ⟨a, ha, rfl⟩

theorem mulEquiv_image_bicommutant {M N : Type*} [Mul M] [Mul N]
    (e : M ≃* N) (S : Set M) :
    e '' Set.centralizer (Set.centralizer S) =
      Set.centralizer (Set.centralizer (e '' S)) := by
  rw [mulEquiv_image_centralizer, mulEquiv_image_centralizer]

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def operatorBicommutant (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))
  centralizer_centralizer' := by simp

theorem operatorBicommutant_coe (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (operatorBicommutant S : Set (H →L[ℂ] H)) =
      Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) := by
  simpa only [StarMemClass.star_coe_eq, Set.union_self] using
    StarSubalgebra.coe_centralizer_centralizer ℂ (S : Set (H →L[ℂ] H))

theorem spatial_image_bicommutant (W : H ≃ₗᵢ[ℂ] K)
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : StarSubalgebra ℂ (K →L[ℂ] K))
    (h : W.conjStarAlgEquiv '' (S : Set (H →L[ℂ] H)) = (T : Set (K →L[ℂ] K))) :
    W.conjStarAlgEquiv '' (operatorBicommutant S : Set (H →L[ℂ] H)) =
      (operatorBicommutant T : Set (K →L[ℂ] K)) := by
  rw [operatorBicommutant_coe, operatorBicommutant_coe]
  exact (mulEquiv_image_bicommutant
    W.conjStarAlgEquiv.toAlgEquiv.toRingEquiv.toMulEquiv (S : Set (H →L[ℂ] H))).trans
    (congrArg (fun s => Set.centralizer (Set.centralizer s)) h)

noncomputable def spatialBicommutantEquiv (W : H ≃ₗᵢ[ℂ] K)
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : StarSubalgebra ℂ (K →L[ℂ] K))
    (h : W.conjStarAlgEquiv '' (S : Set (H →L[ℂ] H)) = (T : Set (K →L[ℂ] K))) :
    (operatorBicommutant S).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant T).toStarSubalgebra :=
  operatorSubalgebraEquivOfImage W.conjStarAlgEquiv
    (operatorBicommutant S).toStarSubalgebra (operatorBicommutant T).toStarSubalgebra
    (spatial_image_bicommutant W S T h)

theorem spatialBicommutantEquiv_apply (W : H ≃ₗᵢ[ℂ] K)
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : StarSubalgebra ℂ (K →L[ℂ] K))
    (h : W.conjStarAlgEquiv '' (S : Set (H →L[ℂ] H)) = (T : Set (K →L[ℂ] K)))
    (x : (operatorBicommutant S).toStarSubalgebra) :
    (spatialBicommutantEquiv W S T h x : K →L[ℂ] K) =
      W.conjStarAlgEquiv (x : H →L[ℂ] H) := rfl

theorem spatialBicommutantEquiv_vacuum_state (W : H ≃ₗᵢ[ℂ] K)
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : StarSubalgebra ℂ (K →L[ℂ] K))
    (h : W.conjStarAlgEquiv '' (S : Set (H →L[ℂ] H)) = (T : Set (K →L[ℂ] K)))
    (Ω : H) (Ξ : K) (hΩ : W Ω = Ξ)
    (x : (operatorBicommutant S).toStarSubalgebra) :
    inner ℂ Ξ ((spatialBicommutantEquiv W S T h x : K →L[ℂ] K) Ξ) =
      inner ℂ Ω ((x : H →L[ℂ] H) Ω) := by
  rw [← hΩ, spatialBicommutantEquiv_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply, W.inner_map_map]

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [StarRing A] [StarRing B]

noncomputable def cyclicComparison_bicommutantEquiv
    (e : A ≃⋆ₐ[ℂ] B) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : H) (Ξ : K)
    (hρ : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (hσ : DenseRange (cyclicEvaluation σ.toAlgHom Ξ))
    (hstate : ∀ a, inner ℂ Ξ (σ (e a) Ξ) = inner ℂ Ω (ρ a Ω)) :
    (operatorBicommutant ρ.range).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant σ.range).toStarSubalgebra :=
  spatialBicommutantEquiv
    (cyclicComparison e ρ.toAlgHom σ.toAlgHom Ω Ξ hρ hσ
      (cyclicComparison_inner_of_state e Ω Ξ ρ σ hstate)) ρ.range σ.range
    (cyclicComparison_image_range e ρ.toAlgHom σ.toAlgHom Ω Ξ hρ hσ
      (cyclicComparison_inner_of_state e Ω Ξ ρ σ hstate))

end CStarAbsorption
