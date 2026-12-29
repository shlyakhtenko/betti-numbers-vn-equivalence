import CStarAbsorption.FaithfulTracialState
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Trace-L2 local AAP and its invariance under trace-preserving star equivalences. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def RelativeTracialAAP (τ : FaithfulTracialState A) (N Q : StarSubalgebra ℂ A) : Prop :=
  ∀ (F : Set A), F.Finite → F ⊆ N → ∀ (z : A) (η ε : ℝ), 0 < η → 0 < ε →
    ∃ α : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (α a) = τ.positiveMap a) ∧
      Set.EqOn α id Q ∧
      (∀ a ∈ F, ‖traceHilbertInclusion (faithfulTraceOfState τ) (α a - a)‖ < η) ∧
      ∃ b ∈ N, ‖traceHilbertInclusion (faithfulTraceOfState τ) (α b - z)‖ < ε

def RelativeTracialAAPWithImplementation (τ : FaithfulTracialState A)
    (N Q E : StarSubalgebra ℂ A) : Prop :=
  ∀ (F : Set A), F.Finite → F ⊆ N → ∀ (z : A) (η ε κ : ℝ),
    0 < η → 0 < ε → 0 < κ →
    ∃ α : A ≃⋆ₐ[ℂ] A, ∃ U : A,
      (∀ a, τ.positiveMap (α a) = τ.positiveMap a) ∧ Set.EqOn α id Q ∧
      (∀ a ∈ F, ‖traceHilbertInclusion (faithfulTraceOfState τ) (α a - a)‖ < η) ∧
      (∃ b ∈ N, ‖traceHilbertInclusion (faithfulTraceOfState τ) (α b - z)‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      Set.EqOn α (fun a => U * a * star U) E

theorem traceHilbertInclusion_norm_of_traceHom
    (τ : FaithfulTracialState A) (υ : FaithfulTracialState B) (f : A →⋆ₐ[ℂ] B)
    (ht : ∀ a, υ.positiveMap (f a) = τ.positiveMap a) (a : A) :
    ‖traceHilbertInclusion (faithfulTraceOfState υ) (f a)‖ =
      ‖traceHilbertInclusion (faithfulTraceOfState τ) a‖ := by
  have he : υ.positiveMap (star (f a) * f a) = τ.positiveMap (star a * a) :=
    (by simpa only [map_mul, map_star] using ht (star a * a))
  simpa only [norm_eq_sqrt_re_inner (𝕜 := ℂ), traceHilbertInclusion_inner] using
    congrArg (fun z : ℂ => Real.sqrt z.re) he

theorem relativeTracialAAPWithImplementation_transport
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q E : StarSubalgebra ℂ A)
    (h : RelativeTracialAAPWithImplementation τ N Q E) :
    RelativeTracialAAPWithImplementation υ (N.map (e : A →⋆ₐ[ℂ] B))
      (Q.map (e : A →⋆ₐ[ℂ] B)) (E.map (e : A →⋆ₐ[ℂ] B)) := by
  have hnorm (a : A) : ‖traceHilbertInclusion (faithfulTraceOfState υ) (e a)‖ =
      ‖traceHilbertInclusion (faithfulTraceOfState τ) a‖ :=
    traceHilbertInclusion_norm_of_traceHom τ υ (e : A →⋆ₐ[ℂ] B) hτ a
  intro F hF hFA z η ε κ hη hε hκ
  have hFin : (e ⁻¹' F).Finite := Set.Finite.preimage e.injective.injOn hF
  have hA : e ⁻¹' F ⊆ N := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := StarSubalgebra.mem_map.mp (hFA hx)
    exact (e.injective heq) ▸ hy
  obtain ⟨α, U, ht, hq, hf, ⟨b, hb, hz⟩, hu, hu', hk, hi⟩ :=
    h (e ⁻¹' F) hFin hA (e.symm z) η ε κ hη hε hκ
  let β := (e.symm.trans α).trans e
  refine ⟨β, e U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change υ.positiveMap (e (α (e.symm x))) = υ.positiveMap x
    rw [hτ, ht, ← hτ, e.apply_symm_apply]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := StarSubalgebra.mem_map.mp hx
    change e (α (e.symm (e y))) = e y
    rw [e.symm_apply_apply, hq hy]
    rfl
  · intro x hx
    have hn := hf (e.symm x) (by simpa using hx)
    change ‖traceHilbertInclusion (faithfulTraceOfState υ) (e (α (e.symm x)) - x)‖ < η
    rw [← e.apply_symm_apply x, ← map_sub,
      hnorm]
    simpa only [e.symm_apply_apply] using hn
  · refine ⟨e b, StarSubalgebra.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    change ‖traceHilbertInclusion (faithfulTraceOfState υ) (e (α (e.symm (e b))) - z)‖ < ε
    rw [e.symm_apply_apply, ← e.apply_symm_apply z, ← map_sub,
      hnorm]
    exact hz
  · simpa only [map_mul, map_star, map_one] using congrArg e hu
  · simpa only [map_mul, map_star, map_one] using congrArg e hu'
  · rw [← map_one e, ← map_sub, StarAlgEquiv.norm_map]
    exact hk
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := StarSubalgebra.mem_map.mp hx
    change e (α (e.symm (e y))) = e U * e y * star (e U)
    rw [e.symm_apply_apply, hi hy, map_mul, map_mul, map_star]

theorem relativeTracialAAPWithImplementation_forget {τ : FaithfulTracialState A}
    {N Q E : StarSubalgebra ℂ A} (h : RelativeTracialAAPWithImplementation τ N Q E) :
    RelativeTracialAAP τ N Q :=
  fun F hF hFN z η ε hη hε => match h F hF hFN z η ε 1 hη hε zero_lt_one with
  | ⟨α, _, ht, hf, hc, hb, _⟩ => ⟨α, ht, hf, hc, hb⟩

theorem relativeTracialAAP_scalarImplementation (τ : FaithfulTracialState A)
    (N Q : StarSubalgebra ℂ A) (h : RelativeTracialAAP τ N Q) :
    RelativeTracialAAPWithImplementation τ N Q ⊥ := by
  intro F hF hFN z η ε κ hη hε hκ
  obtain ⟨α, ht, hf, hc, hb⟩ := h F hF hFN z η ε hη hε
  refine ⟨α, 1, ht, hf, hc, hb, by simp, by simp, by simpa using hκ, ?_⟩
  intro a ha
  obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp ha
  simpa using AlgHomClass.commutes α c

theorem relativeTracialAAP_scalarImplementation_iff (τ : FaithfulTracialState A)
    (N Q : StarSubalgebra ℂ A) :
    RelativeTracialAAPWithImplementation τ N Q ⊥ ↔ RelativeTracialAAP τ N Q :=
  ⟨relativeTracialAAPWithImplementation_forget, relativeTracialAAP_scalarImplementation τ N Q⟩

theorem relativeTracialAAP_transport
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q : StarSubalgebra ℂ A)
    (h : RelativeTracialAAP τ N Q) :
    RelativeTracialAAP υ (N.map (e : A →⋆ₐ[ℂ] B)) (Q.map (e : A →⋆ₐ[ℂ] B)) :=
  relativeTracialAAPWithImplementation_forget
    (relativeTracialAAPWithImplementation_transport e τ υ hτ N Q ⊥
      (relativeTracialAAP_scalarImplementation τ N Q h))

theorem starSubalgebra_map_equiv_symm (e : A ≃⋆ₐ[ℂ] B) (N : StarSubalgebra ℂ A) :
    (N.map (e : A →⋆ₐ[ℂ] B)).map (e.symm : B →⋆ₐ[ℂ] A) = N := by
  apply SetLike.coe_injective
  simp only [StarSubalgebra.coe_map, StarAlgHom.coe_coe, Set.image_image,
    StarAlgEquiv.symm_apply_apply, Set.image_id']

theorem relativeTracialAAPWithImplementation_transport_iff
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q E : StarSubalgebra ℂ A) :
    RelativeTracialAAPWithImplementation τ N Q E ↔
      RelativeTracialAAPWithImplementation υ (N.map (e : A →⋆ₐ[ℂ] B))
        (Q.map (e : A →⋆ₐ[ℂ] B)) (E.map (e : A →⋆ₐ[ℂ] B)) := by
  refine ⟨relativeTracialAAPWithImplementation_transport e τ υ hτ N Q E, fun h => ?_⟩
  simpa only [starSubalgebra_map_equiv_symm] using
    relativeTracialAAPWithImplementation_transport e.symm υ τ
      (fun b => (hτ (e.symm b)).symm.trans (congrArg υ.positiveMap (e.apply_symm_apply b)))
      (N.map (e : A →⋆ₐ[ℂ] B)) (Q.map (e : A →⋆ₐ[ℂ] B)) (E.map (e : A →⋆ₐ[ℂ] B)) h

theorem relativeTracialAAP_transport_iff
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q : StarSubalgebra ℂ A) :
    RelativeTracialAAP τ N Q ↔
      RelativeTracialAAP υ (N.map (e : A →⋆ₐ[ℂ] B)) (Q.map (e : A →⋆ₐ[ℂ] B)) := by
  refine ⟨relativeTracialAAP_transport e τ υ hτ N Q, fun h => ?_⟩
  simpa only [starSubalgebra_map_equiv_symm] using
    relativeTracialAAP_transport e.symm υ τ
      (fun b => (hτ (e.symm b)).symm.trans (congrArg υ.positiveMap (e.apply_symm_apply b)))
      (N.map (e : A →⋆ₐ[ℂ] B)) (Q.map (e : A →⋆ₐ[ℂ] B)) h
end CStarAbsorption
