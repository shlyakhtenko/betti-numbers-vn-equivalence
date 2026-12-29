import CStarAbsorption.MonotoneOperatorLimit
import CStarAbsorption.SpatialBicommutant
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Internal positive suprema of von Neumann algebras agree with ambient operator suprema. -/
namespace CStarAbsorption
open Filter
open scoped Topology

variable {H I : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vonNeumann_strong_limit_mem (V : VonNeumannAlgebra H)
    (T : I → H →L[ℂ] H) (S : H →L[ℂ] H) (l : Filter I) [NeBot l]
    (hT : ∀ i, T i ∈ V) (hlim : ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 (S ξ))) :
    S ∈ V := by
  change S ∈ (V : Set (H →L[ℂ] H))
  rw [← V.centralizer_centralizer]
  intro R hR
  apply ContinuousLinearMap.ext
  intro ξ
  change R (S ξ) = S (R ξ)
  have h1 := R.continuous.continuousAt.tendsto.comp (hlim ξ)
  have he (i : I) : T i (R ξ) = R (T i ξ) :=
    congrArg (fun A : H →L[ℂ] H => A ξ) (hR (T i) (hT i))
  have h2 := hlim (R ξ)
  simp_rw [he] at h2
  exact tendsto_nhds_unique h1 h2

theorem vonNeumann_positive_isLUB_ambient
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (V : VonNeumannAlgebra H) (T : I → V.toStarSubalgebra) (S : V.toStarSubalgebra)
    (hpos : ∀ i, 0 ≤ T i) (hmono : Monotone T) (hS : IsLUB (Set.range T) S) :
    IsLUB (Set.range (fun i => (T i).val)) S.val := by
  have hb (i : I) : ‖(T i).val‖ ≤ ‖S.val‖ :=
    CStarAlgebra.norm_le_norm_of_nonneg_of_le (hpos i) (hS.1 (Set.mem_range_self i))
  have hm : Monotone (fun i => (T i).val) := fun i j hij => hmono hij
  obtain ⟨R, hR, hlim⟩ := monotone_operator_exists_strong_lub
    (fun i => (T i).val) hm ‖S.val‖ (norm_nonneg _) hb
  have hRV : R ∈ V := vonNeumann_strong_limit_mem V _ R atTop (fun i => (T i).property) hlim
  let r : V.toStarSubalgebra := ⟨R, hRV⟩
  have hr : IsLUB (Set.range T) r := by
    constructor
    · rintro _ ⟨i, rfl⟩
      exact hR.1 (Set.mem_range_self i)
    · intro x hx
      apply hR.2
      rintro _ ⟨i, rfl⟩
      exact hx (Set.mem_range_self i)
  have he : r = S := hr.unique hS
  have hev : R = S.val := congrArg Subtype.val he
  exact hev ▸ hR

theorem vonNeumann_positive_tendsto_isLUB
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (V : VonNeumannAlgebra H) (T : I → V.toStarSubalgebra) (S : V.toStarSubalgebra)
    (hpos : ∀ i, 0 ≤ T i) (hmono : Monotone T) (hS : IsLUB (Set.range T) S) (ξ : H) :
    Tendsto (fun i => (T i).val ξ) atTop (𝓝 (S.val ξ)) :=
  monotone_operator_tendsto_lub (fun i => (T i).val) S.val
    (fun _ _ hij => hmono hij) ‖S.val‖ (norm_nonneg _)
    (fun i => CStarAlgebra.norm_le_norm_of_nonneg_of_le (hpos i)
      (hS.1 (Set.mem_range_self i)))
    (vonNeumann_positive_isLUB_ambient V T S hpos hmono hS) ξ

end CStarAbsorption
