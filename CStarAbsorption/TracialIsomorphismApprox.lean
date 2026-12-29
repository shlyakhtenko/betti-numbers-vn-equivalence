import CStarAbsorption.TracialAAPTransport

/-! Trace-L2 nearby-isomorphism clauses and their trace-preserving transport. -/
namespace CStarAbsorption
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def RelativeTracialIsomorphismApprox (τ : FaithfulTracialState A)
    (N Q : StarSubalgebra ℂ A) : Prop :=
  ∀ (F : Set A), F.Finite → F ⊆ N → ∀ ε : ℝ, 0 < ε →
    ∃ φ : N ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val) ∧
      (∀ a : N, a.val ∈ Q → φ a = a.val) ∧
      ∀ a : N, a.val ∈ F →
        ‖traceHilbertInclusion (faithfulTraceOfState τ) (φ a - a.val)‖ < ε

def RelativeTracialIsomorphismApproxWithImplementation (τ : FaithfulTracialState A)
    (N Q E : StarSubalgebra ℂ A) : Prop :=
  ∀ (F : Set A), F.Finite → F ⊆ N → ∀ ε κ : ℝ, 0 < ε → 0 < κ →
    ∃ φ : N ≃⋆ₐ[ℂ] A, ∃ U : A,
      (∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val) ∧
      (∀ a : N, a.val ∈ Q → φ a = a.val) ∧
      (∀ a : N, a.val ∈ F →
        ‖traceHilbertInclusion (faithfulTraceOfState τ) (φ a - a.val)‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      ∀ a : N, a.val ∈ E → φ a = U * a.val * star U

theorem relativeTracialIsomorphismApproxWithImplementation_forget
    {τ : FaithfulTracialState A} {N Q E : StarSubalgebra ℂ A}
    (h : RelativeTracialIsomorphismApproxWithImplementation τ N Q E) :
    RelativeTracialIsomorphismApprox τ N Q :=
  fun F hF hFN ε hε => match h F hF hFN ε 1 hε zero_lt_one with
  | ⟨φ, _, ht, hq, hf, _⟩ => ⟨φ, ht, hq, hf⟩

theorem relativeTracialIsomorphismApprox_scalarImplementation
    (τ : FaithfulTracialState A) (N Q : StarSubalgebra ℂ A)
    (h : RelativeTracialIsomorphismApprox τ N Q) :
    RelativeTracialIsomorphismApproxWithImplementation τ N Q ⊥ := by
  intro F hF hFN ε κ hε hκ
  obtain ⟨φ, ht, hq, hf⟩ := h F hF hFN ε hε
  refine ⟨φ, 1, ht, hq, hf, by simp, by simp, by simpa using hκ, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.mp ha
  have he : a = algebraMap ℂ N c := Subtype.ext hc.symm
  simpa only [he, map_one, star_one, one_mul, mul_one] using AlgHomClass.commutes φ c

theorem relativeTracialIsomorphismApprox_scalarImplementation_iff
    (τ : FaithfulTracialState A) (N Q : StarSubalgebra ℂ A) :
    RelativeTracialIsomorphismApproxWithImplementation τ N Q ⊥ ↔
      RelativeTracialIsomorphismApprox τ N Q :=
  ⟨relativeTracialIsomorphismApproxWithImplementation_forget,
    relativeTracialIsomorphismApprox_scalarImplementation τ N Q⟩

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def starSubalgebraEquivOfImage (e : A ≃⋆ₐ[ℂ] B)
    (S : StarSubalgebra ℂ A) (T : StarSubalgebra ℂ B)
    (h : e '' (S : Set A) = (T : Set B)) : S ≃⋆ₐ[ℂ] T := by
  let f : S →⋆ₐ[ℂ] T :=
    ((e : A →⋆ₐ[ℂ] B).comp S.subtype).codRestrict T
      (fun a => by
        change e a.val ∈ (T : Set B)
        rw [← h]
        exact ⟨a.val, a.property, rfl⟩)
  apply StarAlgEquiv.ofBijective f
  constructor
  · intro a b hab
    exact Subtype.ext (e.injective (congrArg Subtype.val hab))
  · intro b
    have hb : b.val ∈ e '' (S : Set A) := h.symm ▸ b.property
    obtain ⟨a, ha, heq⟩ := hb
    exact ⟨⟨a, ha⟩, Subtype.ext heq⟩

theorem relativeTracialIsomorphismApproxWithImplementation_transport
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ a, υ.positiveMap (e a) = τ.positiveMap a) (N Q E : StarSubalgebra ℂ A)
    (h : RelativeTracialIsomorphismApproxWithImplementation τ N Q E) :
    RelativeTracialIsomorphismApproxWithImplementation υ (N.map (e : A →⋆ₐ[ℂ] B))
      (Q.map (e : A →⋆ₐ[ℂ] B)) (E.map (e : A →⋆ₐ[ℂ] B)) := by
  let r := starSubalgebraEquivOfImage e N (N.map (e : A →⋆ₐ[ℂ] B)) rfl
  have hr (x : N.map (e : A →⋆ₐ[ℂ] B)) : e (r.symm x).val = x.val :=
    congrArg Subtype.val (r.apply_symm_apply x)
  have hnorm (a : A) : ‖traceHilbertInclusion (faithfulTraceOfState υ) (e a)‖ =
      ‖traceHilbertInclusion (faithfulTraceOfState τ) a‖ :=
    traceHilbertInclusion_norm_of_traceHom τ υ (e : A →⋆ₐ[ℂ] B) hτ a
  intro F hF hFN ε κ hε hκ
  have hFin : (e ⁻¹' F).Finite := Set.Finite.preimage e.injective.injOn hF
  have hN : e ⁻¹' F ⊆ N := by
    intro a ha
    obtain ⟨b, hb, heq⟩ := StarSubalgebra.mem_map.mp (hFN ha)
    exact (e.injective heq) ▸ hb
  obtain ⟨φ, U, ht, hq, hf, hu, hu', hk, hi⟩ := h (e ⁻¹' F) hFin hN ε κ hε hκ
  let ψ := (r.symm.trans φ).trans e
  have hm (S : StarSubalgebra ℂ A) (x : N.map (e : A →⋆ₐ[ℂ] B))
      (hx : x.val ∈ S.map (e : A →⋆ₐ[ℂ] B)) : (r.symm x).val ∈ S := by
    obtain ⟨a, ha, heq⟩ := StarSubalgebra.mem_map.mp hx
    exact (e.injective (heq.trans (hr x).symm)) ▸ ha
  refine ⟨ψ, e U, fun x => (hτ (φ (r.symm x))).trans
    ((ht (r.symm x)).trans ((hτ (r.symm x).val).symm.trans
      (congrArg υ.positiveMap (hr x)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (congrArg e (hq _ (hm Q x hx))).trans (hr x)
  · intro x hx
    have hxF : (r.symm x).val ∈ e ⁻¹' F := by
      simpa only [Set.mem_preimage, hr] using hx
    change ‖traceHilbertInclusion (faithfulTraceOfState υ) (e (φ (r.symm x)) - x.val)‖ < ε
    rw [← hr x, ← map_sub, hnorm]
    exact hf _ hxF
  · simpa only [map_mul, map_star, map_one] using congrArg e hu
  · simpa only [map_mul, map_star, map_one] using congrArg e hu'
  · rw [← map_one e, ← map_sub, StarAlgEquiv.norm_map]
    exact hk
  · intro x hx
    change e (φ (r.symm x)) = e U * x.val * star (e U)
    rw [hi _ (hm E x hx), map_mul, map_mul, map_star, hr]

theorem relativeTracialIsomorphismApprox_transport
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q : StarSubalgebra ℂ A)
    (h : RelativeTracialIsomorphismApprox τ N Q) :
    RelativeTracialIsomorphismApprox υ (N.map (e : A →⋆ₐ[ℂ] B))
        (Q.map (e : A →⋆ₐ[ℂ] B)) :=
  relativeTracialIsomorphismApproxWithImplementation_forget
    (relativeTracialIsomorphismApproxWithImplementation_transport e τ υ hτ N Q ⊥
      (relativeTracialIsomorphismApprox_scalarImplementation τ N Q h))

theorem relativeTracialIsomorphismApproxWithImplementation_transport_iff
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q E : StarSubalgebra ℂ A) :
    RelativeTracialIsomorphismApproxWithImplementation τ N Q E ↔
      RelativeTracialIsomorphismApproxWithImplementation υ (N.map (e : A →⋆ₐ[ℂ] B))
        (Q.map (e : A →⋆ₐ[ℂ] B)) (E.map (e : A →⋆ₐ[ℂ] B)) := by
  refine ⟨relativeTracialIsomorphismApproxWithImplementation_transport e τ υ hτ N Q E,
    fun h => ?_⟩
  simpa only [starSubalgebra_map_equiv_symm] using
    relativeTracialIsomorphismApproxWithImplementation_transport e.symm υ τ
      (fun b => (hτ (e.symm b)).symm.trans (congrArg υ.positiveMap (e.apply_symm_apply b)))
      (N.map (e : A →⋆ₐ[ℂ] B)) (Q.map (e : A →⋆ₐ[ℂ] B))
      (E.map (e : A →⋆ₐ[ℂ] B)) h

theorem relativeTracialIsomorphismApprox_transport_iff
    (e : A ≃⋆ₐ[ℂ] B) (τ : FaithfulTracialState A) (υ : FaithfulTracialState B)
    (hτ : ∀ x, υ.positiveMap (e x) = τ.positiveMap x) (N Q : StarSubalgebra ℂ A) :
    RelativeTracialIsomorphismApprox τ N Q ↔
      RelativeTracialIsomorphismApprox υ (N.map (e : A →⋆ₐ[ℂ] B))
        (Q.map (e : A →⋆ₐ[ℂ] B)) := by
  refine ⟨relativeTracialIsomorphismApprox_transport e τ υ hτ N Q, fun h => ?_⟩
  simpa only [starSubalgebra_map_equiv_symm] using
    relativeTracialIsomorphismApprox_transport e.symm υ τ
      (fun b => (hτ (e.symm b)).symm.trans (congrArg υ.positiveMap (e.apply_symm_apply b)))
      (N.map (e : A →⋆ₐ[ℂ] B)) (Q.map (e : A →⋆ₐ[ℂ] B)) h

end CStarAbsorption
