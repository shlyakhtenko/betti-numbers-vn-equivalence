import Microstates.WeakOperators
import Microstates.TraceProjection
import Microstates.JonesDistance

/-! Trace-preserving expectations for concrete von Neumann subalgebras.
The trace is represented by a vector, as in the tracial GNS model. -/
namespace Microstates.Inclusion

open WeakOperators TraceProjection TraceDistance Laplacian
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
  {τ : A →ₗ[ℂ] ℂ} {D : StarSubalgebra ℂ A} {M : VonNeumannAlgebra H}
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ξ : H}

/-- A faithful concrete realization, with D represented as a bicommutant. -/
structure Realizes (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (M : VonNeumannAlgebra H) : Prop where
  norm : ∀ x, ‖π x‖ = ‖x‖
  vector : ∀ x, τ x = inner ℂ ξ (π x ξ)
  image : π '' (D : Set A) = (M : Set (H →L[ℂ] H))

variable (h : Realizes τ D π ξ M)
include h

theorem isClosed : IsClosed (D : Set A) := by
  have hi : Isometry π := AddMonoidHomClass.isometry_of_norm π h.norm
  rw [← Set.preimage_image_eq (D : Set A) hi.injective, h.image]
  apply IsClosed.preimage hi.continuous
  rw [← M.commutant_commutant, VonNeumannAlgebra.coe_commutant]
  exact Set.isClosed_centralizer _

theorem image_ball :
    (fun d : D => orbit (π d.val)) '' Metric.closedBall (0 : D) 1 = contractions M := by
  ext f
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨π d.val, ⟨?_, ?_⟩,rfl⟩
    · change π d.val ∈ (M : Set (H →L[ℂ] H))
      rw [← h.image]
      exact ⟨_, d.property, rfl⟩
    · rw [h.norm]
      simpa [Metric.mem_closedBall] using hd
  · rintro ⟨T,⟨hT,hb⟩,rfl⟩
    change T ∈ (M : Set (H →L[ℂ] H)) at hT
    rw [← h.image] at hT
    obtain ⟨x,hx,rfl⟩ := hT
    refine ⟨⟨x,hx⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (h.norm x).symm.trans_le hb

theorem pairing (x : A) (d : D) :
    re τ (star d.val * x) = (inner ℂ (π d.val ξ) (π x ξ)).re := by
  change (τ _).re = _
  rw [h.vector, map_mul, map_star, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem compact_ball : CompactBall τ D := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  have ex (f : contractions M) : ∃ d ∈ Metric.closedBall (0 : D) 1,
      orbit (π d.val) = f.val := by
    exact (Set.ext_iff.mp (image_ball h) f.val).mpr f.property
  choose d hd he using ex
  let p : contractions M → Pairings D := fun f => pairD τ D (d f)
  have hc : Continuous p := by
    apply WeakBilin.continuous_of_continuous_eval (Module.Dual.eval ℝ D).flip
    intro z
    let φ := InnerProductSpace.toDual ℝ H (π z.val ξ)
    have hp : Continuous (fun f : contractions M =>
        φ ((toWeakSpace ℝ H).symm (f.val ξ))) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ H).flip φ).comp
        ((continuous_apply ξ).comp continuous_subtype_val)
    apply hp.congr
    intro f
    change φ _ = re τ (star z.val * (d f).val)
    rw [pairing h, ← he f]
    rfl
  have hr : Set.range p = pairD τ D '' Metric.closedBall 0 1 := by
    ext a
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨d f,hd f,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      let f : contractions M := ⟨orbit (π y.val), by rw [← image_ball h]; exact ⟨y,hy,rfl⟩⟩
      refine ⟨f, ?_⟩
      apply LinearMap.ext
      intro z
      change re τ (star z.val * (d f).val) = re τ (star z.val * y.val)
      rw [pairing h, pairing h]
      have eq : π (d f).val ξ = π y.val ξ := (toWeakSpace ℝ H).injective (congrFun (he f) ξ)
      rw [eq]
  letI : CompactSpace (contractions M) := isCompact_iff_compactSpace.mp (compact M)
  rw [CompactBall, ← hr]
  exact isCompact_range hc

theorem expectation (ht : FaithfulTrace τ) :
    ∃ E : A →ₗ[ℂ] A, IsExpectation τ D E ∧ (∀ x, ‖E x‖ ≤ ‖x‖) ∧ ∀ d ∈ D, E d = d := by
  letI := isClosed h
  exact exists_expectation ht (compact_ball h)

variable {G : Type*} [Group G] {μ : G → ℝ} {K : ℝ} {F : Finset G}
  {α : G → (A ≃⋆ₐ[ℂ] A)} {V : G → A}

/-- Lemma 3.3 in the concrete tracial representation, with no expectation
or Jones projection among its hypotheses. -/
theorem jones (ht : FaithfulTrace τ) (hs : Summable μ) (ho : weighted μ ≤ K • generators F)
    (hα : ∀ g x, τ (α g x) = τ x) (hinv : ∀ g x, α g x ∈ D ↔ x ∈ D)
    (hu : ∀ g, V g ∈ unitary A) (hv : ∀ g k, V (g * k) = V g * α g (V k)) :
    (∀ g, distanceSq τ D (V g⁻¹) = distanceSq τ D (V g)) ∧
    Summable (fun g => μ g * distanceSq τ D (V g)) ∧
    (∑' g, μ g * distanceSq τ D (V g)) ≤ K * ∑ g ∈ F, distanceSq τ D (V g) := by
  obtain ⟨P,hP,_⟩ := expectation h ht
  exact JonesDistance.faithful (isClosed h) ht.faithful hs ho hP ht.nonneg ht.trace ht.one
    hα hinv hu hv

end Microstates.Inclusion
