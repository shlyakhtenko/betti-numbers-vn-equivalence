import Microstates.SpatialRows
import Microstates.UltraModels
import Microstates.JungPacking

namespace Microstates.Proposition41
open scoped ProductOrder ENNReal ComplexOrder
open MatrixTower QuotientLift
variable {R U : Type*} [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R] {τ : R →ₚ[ℂ] ℂ}
open RightAction ComplexRows CoarseAction CoarseIsometry
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {C : ℝ}

theorem packing (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (q : Seq R →⋆ₐ[ℂ] U) (hq : Function.Surjective q)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (q z))))
    (M : StarSubalgebra ℂ A) [IsClosed (M : Set A)]
    (π : M →⋆ₐ[ℂ] U) (hp : ∀ a : M, σ (π a) = φ a)
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hM : ∀ i, X i ∈ M)
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (T : coarse φ X n →L[ℂ] coarse φ X m) (hT : SpatialRows.spatial T) :
    ∃ hne : Approximable φ.toLinearMap X (Jung.cutoff X),
    ∃ e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X (fun j : Fin m => S j),
      (∀ p, (e (basic φ X p) : φ.GNS) = noise φ X (fun j : Fin m => S j) p) ∧
      (CoarseRank.rowSpace (CoarseSupport.rows T)).map (realize e).toLinearMap =
        bimodule φ htr X (fun i => realize e (CoarseSupport.rows T i)) ∧
      ∀ (Y : ℝ → Fin n → A), 0 ≤ C →
        quadratic φ X Y (fun i => realize e (CoarseSupport.rows T i)) C →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Y ε j ∈ GeneratedCore.generated φ X S) →
        CoarseRank.dimension (CoarseSupport.rows T) = CoarseSupport.rank T ∧
        CoarseSupport.rank T ≤ Jung.deltaZero φ.toLinearMap X hne := by
  have hne := UltraModels.of_embedding (φ := φ.toLinearMap) D ht f q hq σ hu M π hp hM hxs
  obtain ⟨e,he⟩ := CoarseIsometry.isometry φ X (fun j : Fin m => S j) hτ htr
    (WickPacking.restrict_free φ hf m) hx (fun i => hs i) (fun i => WickChain.centered (hw i))
    (fun i => WickChain.variance (hw i) hτ) (fun i => hsall i)
  have hr := SpatialRows.right_matrix hT htr e he
  obtain ⟨u,hgen,hpack⟩ := JungPacking.rank_bound (C := C) φ hτ hfaith hne hw htr B hf hs hx hxs hsall T hr
  refine ⟨hne,u,hgen,CoarseRank.transport htr u hgen (CoarseSupport.rows T) hxs,?_⟩
  intro Y hC hy hlaw hg
  exact ⟨(CoarseSupport.rank_eq T hr).symm, hpack Y hC hy hlaw hg⟩

end Microstates.Proposition41
