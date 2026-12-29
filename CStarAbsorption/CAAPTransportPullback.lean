import CStarAbsorption.CAAPTransport
import CStarAbsorption.CAAPComposition

/-! Transport relative CAAP through actual trace-preserving star equivalences. -/
namespace CStarAbsorption
variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]

theorem starEquiv_symm_mem_preimage (e : B ≃⋆ₐ[ℂ] C) (S : Set C)
    {x : C} (hx : x ∈ S) : e.symm x ∈ e ⁻¹' S :=
  (congrArg (fun z : C => z ∈ S) (e.apply_symm_apply x)).mpr hx

theorem starEquiv_sub_norm (e : B ≃⋆ₐ[ℂ] C) (a : B) (z : C) :
    ‖e a - z‖ = ‖a - e.symm z‖ := by
  simpa only [map_sub, e.apply_symm_apply] using StarAlgEquiv.norm_map e (a - e.symm z)

/-- Transport requires no separability or continuity hypotheses beyond the actual equivalence. -/
theorem relativeNormCAAPWithImplementation_transport_comap
    (e : B ≃⋆ₐ[ℂ] C) (τB : B → ℂ) (τC : C → ℂ)
    (he : ∀ b, τC (e b) = τB b) (A Q E : StarSubalgebra ℂ C)
    (h : RelativeNormCAAPWithImplementation τB (A.comap (e : B →⋆ₐ[ℂ] C))
      (Q.comap (e : B →⋆ₐ[ℂ] C)) (E.comap (e : B →⋆ₐ[ℂ] C))) :
    RelativeNormCAAPWithImplementation τC A Q E :=
  fun F hF hFA z η ε κ hη hε hκ =>
    match h (e ⁻¹' F) (hF.preimage e.injective.injOn) (fun _ hx => hFA hx)
      (e.symm z) η ε κ hη hε hκ with
    | ⟨α, U, ht, hf, hm, ⟨b, hb, ha⟩, hl, hr, hU, hi⟩ =>
      let β := e.symm.trans (α.trans e)
      let hu := Unitary.mem_iff.mp (Unitary.map_mem e (Unitary.mem_iff.mpr ⟨hl, hr⟩))
      ⟨β, e U,
        fun x => (he (α (e.symm x))).trans ((ht (e.symm x)).trans
          ((he (e.symm x)).symm.trans (congrArg τC (e.apply_symm_apply x)))),
        fun x hx => (congrArg e (hf (starEquiv_symm_mem_preimage e Q hx))).trans
          (e.apply_symm_apply x),
        fun x hx => (starEquiv_sub_norm e (α (e.symm x)) x).trans_lt
          (hm (e.symm x) (starEquiv_symm_mem_preimage e F hx)),
        ⟨e b, hb, (show ‖β (e b) - z‖ = ‖α b - e.symm z‖ from by
          simpa only [β, StarAlgEquiv.trans_apply, e.symm_apply_apply] using
            starEquiv_sub_norm e (α b) z).trans_lt ha⟩,
        hu.1, hu.2, (composition_map_norm e U).trans_lt hU,
        fun x hx => by
          simpa only [β, StarAlgEquiv.trans_apply, map_mul, map_star, e.apply_symm_apply] using
            congrArg e (hi (starEquiv_symm_mem_preimage e E hx))⟩

theorem relativeNormCAAP_transport_comap
    (e : B ≃⋆ₐ[ℂ] C) (τB : B → ℂ) (τC : C → ℂ)
    (he : ∀ b, τC (e b) = τB b) (A Q : StarSubalgebra ℂ C)
    (h : RelativeNormCAAP τB (A.comap (e : B →⋆ₐ[ℂ] C))
      (Q.comap (e : B →⋆ₐ[ℂ] C))) : RelativeNormCAAP τC A Q :=
  fun F hF hFA z η ε hη hε =>
    match h (e ⁻¹' F) (hF.preimage e.injective.injOn) (fun _ hx => hFA hx)
      (e.symm z) η ε hη hε with
    | ⟨α, ht, hf, hm, b, hb, ha⟩ =>
      let β := e.symm.trans (α.trans e)
      ⟨β,
        fun x => (he (α (e.symm x))).trans ((ht (e.symm x)).trans
          ((he (e.symm x)).symm.trans (congrArg τC (e.apply_symm_apply x)))),
        fun x hx => (congrArg e (hf (starEquiv_symm_mem_preimage e Q hx))).trans
          (e.apply_symm_apply x),
        fun x hx => (starEquiv_sub_norm e (α (e.symm x)) x).trans_lt
          (hm (e.symm x) (starEquiv_symm_mem_preimage e F hx)),
        ⟨e b, hb, (show ‖β (e b) - z‖ = ‖α b - e.symm z‖ from by
          simpa only [β, StarAlgEquiv.trans_apply, e.symm_apply_apply] using
            starEquiv_sub_norm e (α b) z).trans_lt ha⟩⟩

theorem starEquiv_comap_map (e : B ≃⋆ₐ[ℂ] C) (A : StarSubalgebra ℂ B) :
    (A.map (e : B →⋆ₐ[ℂ] C)).comap (e : B →⋆ₐ[ℂ] C) = A :=
  SetLike.ext (fun (x : B) =>
    show (∃ y ∈ A, e y = e x) ↔ x ∈ A from
      ⟨(fun ⟨_, hy, he⟩ => e.injective he ▸ hy), fun hx => ⟨x, hx, rfl⟩⟩)

theorem relativeNormCAAP_transport
    (e : B ≃⋆ₐ[ℂ] C) (τB : B → ℂ) (τC : C → ℂ)
    (he : ∀ b, τC (e b) = τB b) (A Q : StarSubalgebra ℂ B)
    (h : RelativeNormCAAP τB A Q) :
    RelativeNormCAAP τC (A.map (e : B →⋆ₐ[ℂ] C)) (Q.map (e : B →⋆ₐ[ℂ] C)) :=
  relativeNormCAAP_transport_comap e τB τC he
    (A.map (e : B →⋆ₐ[ℂ] C)) (Q.map (e : B →⋆ₐ[ℂ] C))
    (by simpa only [starEquiv_comap_map] using h)

end CStarAbsorption
