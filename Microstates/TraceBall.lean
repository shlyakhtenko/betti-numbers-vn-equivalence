import Microstates.Inclusion
import Microstates.GraphClosure
import Microstates.RotationCauchy

namespace Microstates.TraceBall
open CStarAbsorption TraceProjection TraceDistance
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem compact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A)
    (K : D →L[ℂ] H) (hi : Function.Injective K)
    (hp : ∀ x y : D, inner ℂ (K x) (K y) = L (star x.val * y.val))
    (hc : IsClosed (K '' Metric.closedBall 0 1)) : CompactBall L D := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  let C := toWeakSpace ℝ H '' (K '' Metric.closedBall 0 1)
  have hC : IsCompact C := by
    apply WeakCompact.weak_compact _ hc
    · exact (convex_closedBall (0 : D) 1).linear_image (K.toLinearMap.restrictScalars ℝ)
    · refine (show Bornology.IsBounded (Metric.closedBall (0 : H) ‖K‖) from Metric.isBounded_closedBall).subset ?_
      rintro _ ⟨x,hx,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
      exact (K.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have ex (f : C) : ∃ d ∈ Metric.closedBall (0 : D) 1, toWeakSpace ℝ H (K d) = f.val := by
    obtain ⟨_,⟨d,hd,rfl⟩,he⟩ := f.property
    exact ⟨d,hd,he⟩
  choose d hd he using ex
  let p : C → Pairings D := fun f => pairD L D (d f)
  have cont : Continuous p := by
    apply WeakBilin.continuous_of_continuous_eval (Module.Dual.eval ℝ D).flip
    intro z
    let φ := InnerProductSpace.toDual ℝ H (K z)
    have h : Continuous (fun f : C => φ ((toWeakSpace ℝ H).symm f.val)) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ H).flip φ).comp continuous_subtype_val
    apply h.congr
    intro f
    change φ _ = (L (star z.val * (d f).val)).re
    rw [← hp, ← he f]
    rfl
  have hr : Set.range p = pairD L D '' Metric.closedBall 0 1 := by
    ext a
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨d f,hd f,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      let f : C := ⟨toWeakSpace ℝ H (K y),⟨_,⟨y,hy,rfl⟩,rfl⟩⟩
      exact ⟨f,congrArg (pairD L D) (hi ((toWeakSpace ℝ H).injective (he f)))⟩
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  rw [CompactBall, ← hr]
  exact isCompact_range cont

open scoped GraphClosure
variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
    (S : StarSubalgebra ℂ A)
local notation "N" => BoundedClosure.algebra τ S
local notation "μ" => closedStageState τ N
local notation "J" => traceHilbertInclusion (faithfulTraceOfState μ)

theorem expectation (hc : WickLimit.Complete τ) :
    ∃ E : A →ₗ[ℂ] A, IsExpectation τ.positiveMap.toLinearMap N E := by
  let K : N →L[ℂ] TraceHilbert (faithfulTraceOfState μ) :=
    ⟨J,traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous μ)⟩
  have hb : IsClosed (K '' Metric.closedBall 0 1) := by
    simpa only [Set.image,Metric.mem_closedBall,dist_zero_right] using
      GraphClosure.balls τ S hc 1 zero_le_one
  have h := compact τ.positiveMap.toLinearMap N K
    (traceHilbertInclusion_injective _) (fun x y => traceHilbertInclusion_inner _ x y) hb
  obtain ⟨E,hE,_⟩ := exists_expectation (RotationCauchy.faithful τ) h
  exact ⟨E,hE⟩

end
end Microstates.TraceBall
