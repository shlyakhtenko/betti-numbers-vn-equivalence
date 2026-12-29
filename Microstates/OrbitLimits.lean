import Microstates.OrbitModel

namespace Microstates.OrbitLimits
open MatrixTuple MicrostateProfile OrbitWord UniformLift Filter Topology JointTrace
  TracialAction MatrixSize PolynomialModel OrbitDecoder
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {m n : ℕ} {X : Fin n → A} {Y : Fin m → A} {M : ℕ → ℕ}
  {x : ∀ k, Space n (M k)} {y : ∀ k, Space m (M k)}

def residual (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (Y : Fin m → A) (p : Fin n → Poly m) :=
  ∑ i, ‖embed φ (X i - eval Y (p i))‖

theorem approximate (φ : A →ₚ[ℂ] ℂ)
    (h : ∀ i, embed φ (X i) ∈ closure (embed φ '' (Algebra.adjoin ℂ (Set.range Y) : Set A)))
    {ε : ℝ} (he : 0 < ε) : ∃ p, residual φ X Y p < ε := by
  have ha (i : Fin n) : ∃ p : Poly m, ‖embed φ (X i - eval Y p)‖ < ε/(n+1) := by
    obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (h i) (ε/(n+1)) (by positivity)
    obtain ⟨p,rfl⟩ := OrbitModel.polynomial Y ha
    exact ⟨p,by rwa [map_sub,← dist_eq_norm]⟩
  choose p hp using ha
  refine ⟨p,(Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i).le).trans_lt ?_⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by nlinarith)

theorem scalar (hx : ∀ i, IsSelfAdjoint (X i))
    (ht : traceLimit (model X 0 x 0) φ.toLinearMap atTop)
    {a : A} {b : ∀ k, Mat (M k)} (ha : paired (model X 0 x 0) a b) :
    Tendsto (fun k => size (b k)) atTop (𝓝 ‖embed φ a‖) := by
  have hs : paired (model X 0 x 0) (star a) (fun k => star (b k)) :=
    BoundedModel.star_mem hx (fun _ => IsSelfAdjoint.zero _) ha
  have hv := ht (star a * a) (fun k => star (b k) * b k) (mul_mem hs ha)
  have ht' : Tendsto (fun k => size (b k)^2) atTop (𝓝 (‖embed φ a‖^2)) := by
    rw [TracialAction.norm_sq]
    simp only [MatrixSize.square,← MatrixTuple.tr_star_mul, HilbertSchmidt.energy]
    exact (Complex.continuous_re.tendsto _).comp hv
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (nonneg _)] using ht'.sqrt

theorem result (hx : ∀ i, IsSelfAdjoint (X i))
    (ht : traceLimit (model X 0 x 0) φ.toLinearMap atTop)
    (hy : ∀ i, paired (model X 0 x 0) (Y i) (fun k => matrix (y k) i))
    (p : Fin n → Poly m) :
    Tendsto (fun k => error p (x k) (y k)) atTop (𝓝 (residual φ X Y p)) := by
  have hm (q : Poly m) : paired (model X 0 x 0) (eval Y q)
      (fun k => eval (matrix (y k)) q) := by
    induction q with
    | nil => exact (model X 0 x 0).zero_mem
    | cons t q ih =>
      simp only [OrbitWord.cons]
      exact add_mem ((model X 0 x 0).smul_mem
        (word_mem _ (x := fun k => matrix (y k)) hy t.2) t.1) ih
  apply tendsto_finsetSum
  intro i _
  exact scalar hx ht (a := X i - eval Y (p i))
    (b := fun k => matrix (x k) i - eval (matrix (y k)) (p i))
    (sub_mem (input X 0 x 0 i) (hm (p i)))

theorem continuity (htr : ∀ a b, φ (a*b) = φ (b*a)) {U : ℕ → Fin m → A}
    (hu : ∀ j, Tendsto (fun k => embed φ (U k j)) atTop (𝓝 (embed φ (Y j))))
    {R : ℝ} (hb : ∀ k j, ‖U k j‖ ≤ R) (p : Fin n → Poly m) :
    Tendsto (fun k => residual φ X (U k) p) atTop (𝓝 (residual φ X Y p)) := by
  have hw (q : Poly m) : Tendsto (fun k => embed φ (eval (U k) q)) atTop
      (𝓝 (embed φ (eval Y q))) := by
    induction q with
    | nil => exact tendsto_const_nhds
    | cons t q ih =>
      simp only [OrbitWord.cons,map_add,map_smul]
      exact ((WordContinuity.words htr hu hb t.2).const_smul t.1).add ih
  apply tendsto_finsetSum
  intro i _
  simp only [map_sub]
  exact (tendsto_const_nhds.sub (hw (p i))).norm

end
end Microstates.OrbitLimits
