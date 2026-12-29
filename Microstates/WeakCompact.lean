import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Weak compactness for the coefficient space in Lemma 2.4

We work over the reals, as in the convex separation argument. Riesz representation
makes the canonical embedding onto the bidual, so Banach–Alaoglu applies.
-/

namespace Microstates.WeakCompact

open InnerProductSpace NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Evaluate a functional on the bidual at all Riesz functionals, and use Riesz again. -/
theorem onto_bidual : Function.Surjective (inclusionInDoubleDualWeak ℝ H) := by
  intro φ
  let ψ : StrongDual ℝ H :=
    (StrongDual.toWeakDual.symm φ).comp (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨x, hx⟩ := (toDual ℝ H).surjective ψ
  refine ⟨toWeakSpace ℝ H x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨y, rfl⟩ := (toDual ℝ H).surjective f
  change inner ℝ y x = ψ y
  rw [← hx, toDual_apply_apply, real_inner_comm]

theorem closure_compact {S : Set H} (hb : Bornology.IsBounded S) :
    IsCompact (closure (toWeakSpace ℝ H '' S)) := by
  apply NormedSpace.isCompact_closure_of_isBounded
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
  · exact fun φ _ => onto_bidual φ

theorem weak_compact {S : Set H} (hb : Bornology.IsBounded S) (hc : IsClosed S)
    (hv : Convex ℝ S) : IsCompact (toWeakSpace ℝ H '' S) := by
  have h := closure_compact hb
  rwa [← hv.toWeakSpace_closure ℝ, hc.closure_eq] at h

theorem weak_compact_of_sq_le {S : Set H} {R : ℝ} (hb : ∀ x ∈ S, ‖x‖ ^ 2 ≤ R)
    (hc : IsClosed S) (hv : Convex ℝ S) : IsCompact (toWeakSpace ℝ H '' S) :=
  weak_compact (isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt R, fun x hx => Real.le_sqrt_of_sq_le (hb x hx)⟩) hc hv

end Microstates.WeakCompact
