import CStarAbsorption.StrongOperatorProducts
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Pointwise strong limits of C*-algebra representations are star homomorphisms. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {A H I : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def starAlgHomOfStrongLimit (l : Filter I) [l.NeBot]
    (f : I → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : A → H →L[ℂ] H)
    (hS : ∀ a x, Tendsto (fun n => f n a x) l (𝓝 (S a x))) :
    A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := S
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    exact tendsto_nhds_unique (hS 1 x)
      (by simpa only [map_one, ContinuousLinearMap.one_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : I => x) l (𝓝 x)))
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    exact tendsto_nhds_unique (hS (a * b) x)
      (by simpa only [map_mul] using (strongOperator_mul_tendsto l
        (fun n => f n a) (fun n => f n b) (S a) (S b) ‖a‖
        (fun n => NonUnitalStarAlgHom.norm_apply_le (f n) a) (hS a) (hS b) x))
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    exact tendsto_nhds_unique (hS 0 x)
      (by simpa only [map_zero, ContinuousLinearMap.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : I => (0 : H)) l (𝓝 0)))
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    exact tendsto_nhds_unique (hS (a + b) x)
      (by simpa only [map_add, ContinuousLinearMap.add_apply] using (hS a x).add (hS b x))
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro x
    exact tendsto_nhds_unique (hS (algebraMap ℂ A c) x)
      (by simpa only [AlgHomClass.commutes] using
        (tendsto_const_nhds : Tendsto (fun _ : I => (algebraMap ℂ (H →L[ℂ] H) c) x)
          l (𝓝 ((algebraMap ℂ (H →L[ℂ] H) c) x))))
  map_star' a := strongOperator_star_limit l (fun n => f n a) (S a) (S (star a))
    (hS a) (by simpa only [map_star] using hS (star a))

theorem strongLimit_vector_state (l : Filter I) [l.NeBot]
    (f : I → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : A → H →L[ℂ] H)
    (hS : ∀ a x, Tendsto (fun n => f n a x) l (𝓝 (S a x)))
    (Ω : H) (τ : A → ℂ) (hτ : ∀ n a, inner ℂ Ω (f n a Ω) = τ a) (a : A) :
    inner ℂ Ω (starAlgHomOfStrongLimit l f S hS a Ω) = τ a := by
  have h : Tendsto (fun n => inner ℂ Ω (f n a Ω)) l
      (𝓝 (inner ℂ Ω (S a Ω))) := tendsto_const_nhds.inner (hS a Ω)
  exact tendsto_nhds_unique h (by simpa only [hτ] using
    (tendsto_const_nhds : Tendsto (fun _ : I => τ a) l (𝓝 (τ a))))

theorem strongLimit_fixed (l : Filter I) [l.NeBot]
    (f : I → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : A → H →L[ℂ] H)
    (hS : ∀ a x, Tendsto (fun n => f n a x) l (𝓝 (S a x)))
    (a : A) (T : H →L[ℂ] H) (ha : ∀ n, f n a = T) :
    starAlgHomOfStrongLimit l f S hS a = T := by
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique (hS a x) (by simpa only [ha] using
    (tendsto_const_nhds : Tendsto (fun _ : I => T x) l (𝓝 (T x))))

theorem strongLimit_implementation (l : Filter I) [l.NeBot]
    (f : I → A →⋆ₐ[ℂ] (H →L[ℂ] H)) (S : A → H →L[ℂ] H)
    (hS : ∀ a x, Tendsto (fun n => f n a x) l (𝓝 (S a x)))
    (ι : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (U : I → H →L[ℂ] H) (V : H →L[ℂ] H)
    (hU : Tendsto U l (𝓝 V)) (E : Set A)
    (himpl : ∀ n a, a ∈ E → f n a = U n * ι a * star (U n)) :
    ∀ a ∈ E, starAlgHomOfStrongLimit l f S hS a = V * ι a * star V := by
  intro a ha
  have hn : Tendsto (fun n => U n * ι a * star (U n)) l (𝓝 (V * ι a * star V)) :=
    (hU.mul tendsto_const_nhds).mul hU.star
  apply ContinuousLinearMap.ext
  intro x
  have heval : Continuous (fun T : H →L[ℂ] H => T x) :=
    continuous_id.clm_apply continuous_const
  exact tendsto_nhds_unique (hS a x)
    (by simpa only [himpl _ a ha] using heval.continuousAt.tendsto.comp hn)

end CStarAbsorption
