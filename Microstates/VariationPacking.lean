import Microstates.JointLift

/-! The perturbation estimate in Proposition 4.1 conditional on random matrix
approximation and existence of joint lifts. -/
namespace Microstates.VariationPacking
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {R C : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

theorem displacement {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x y v : H} {ε C M : ℝ} (he : 0 < ε) (hc : C * ε < 1) (hv : ‖v‖ ≤ M)
    (hy : ‖y - x - ε • v‖ ≤ C * ε^2) :
    ‖y - x‖ ≤ (M+1)*ε := by
  have h := norm_sub_norm_le (y-x) (ε • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he] at h
  linarith [mul_le_mul_of_nonneg_left hv he.le, mul_lt_mul_of_pos_right hc he]

theorem bound [∀ N, IsProbabilityMeasure (μ N)]
    (hτ : φ 1 = 1) (hR : 0 ≤ R) (hne : Approximable φ.toLinearMap X R)
    (hH : ∀ N, HasLaw (first Z m N) (SmallBall.scaledGaussian (Space m N) N) (μ N))
    (hlikely : Likely φ.toLinearMap X S R μ Z)
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option (Fin m) → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : Fin m, S i ∈ B (some i))
    (hz : ∀ i : Fin m, φ (S i) = 0) (hv : ∀ i : Fin m, φ (S i * S i) = 1)
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hss : ∀ i : Fin m, IsSelfAdjoint (S i))
    (V : Fin n → φ.GNS)
    (hV : ∀ i, V i ∈ bimodule φ htr X (fun j : Fin m => embed φ (S j)))
    (Y : ℝ → Fin n → A) (hC : 0 ≤ C) (hy : quadratic φ X Y V C)
    (hlaw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w))
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), liftable φ X S R (Y ε)) :
    (∑ i : Fin m, ‖(bimodule φ htr X V).starProjection (embed φ (S i))‖^2) ≤
      MicrostateProfile.dimension φ.toLinearMap X R := by
  obtain ⟨P,Q,hp,hq,ht,hr⟩ := approximants htr hxs hy (fun j : Fin m => S j.val) hss hV
  let L := Real.sqrt n * (‖V‖+1) + 1
  let K := Real.sqrt n * (C+1)
  refine BimodulePacking.projection_bound φ Q hτ hR hne hH
    (show 0 ≤ L by unfold L; positivity) (show 0 < K+4 by unfold K; positivity)
    hlikely ?_ htr B hf hs hz hv hx hxs hss P hp (Eventually.of_forall hq) V ht
  have ht₀ : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).const_mul C
  filter_upwards [hy,hr,hlaw,hlift,ht₀.eventually (gt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with ε hε hres hl hli hc he
  have he' : 0 < ε := he
  intro i
  exact sequential Z (hq ε) hli hl hxs (fun j => (hε j).1)
    (hp ε X _ hxs hss) (by positivity : 0 ≤ (C+1)*ε^2)
    (by positivity : 0 ≤ (‖V‖+1)*ε) (fun j => (hres j).le)
    (fun j => displacement he' hc (norm_le_pi_norm V j) (hε j).2)
    (by unfold K; linarith [sq_pos_of_pos he']) (by unfold L; linarith) i

end Microstates.VariationPacking
