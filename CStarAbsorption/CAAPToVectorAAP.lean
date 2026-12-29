import CStarAbsorption.CAAPCyclicFiniteTransfer
import CStarAbsorption.CyclicGNSInclusion
import CStarAbsorption.CAAPIsomorphism

/-! General CAAP passage to normal relative AAP in a cyclic representation. -/
namespace CStarAbsorption
variable {B H : Type*} [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operatorBicommutant_membership (S : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) :
    T ∈ (operatorBicommutant S).toStarSubalgebra ↔
      T ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) :=
  Set.ext_iff.mp (operatorBicommutant_coe S) T

set_option maxHeartbeats 1200000 in
theorem caap_to_relativeVectorAAPWithImplementation
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (A Q E : StarSubalgebra ℂ B)
    (h : RelativeNormCAAPWithImplementation (fun a => inner ℂ Ω (ρ a Ω)) A Q E) :
    RelativeVectorAAPWithImplementation Ω
      (operatorBicommutant ρ.range).toStarSubalgebra
      (operatorBicommutant (A.map ρ)).toStarSubalgebra
      (operatorBicommutant (Q.map ρ)).toStarSubalgebra
      (operatorBicommutant (E.map ρ)).toStarSubalgebra :=
  fun F hF hFA Z η ε κ hη hε hκ =>
    match caap_cyclic_finite_transfer ρ Ω hcyc A Q E h
      (Subtype.val '' F) (hF.image Subtype.val)
      (fun _ hT => match hT with | ⟨T, hT, he⟩ => he ▸
        (operatorBicommutant_membership (A.map ρ) T.val).mp (hFA T hT))
      Z.val η ε κ hη hε hκ with
    | ⟨α, hα, U, hfix, hclose, hhit, hU, hU', hsmall, hinner⟩ =>
      let j := gnsRepresentationIntoBicommutant ρ
      let u : unitary B := ⟨U, Unitary.mem_iff.mpr ⟨hU, hU'⟩⟩
      ⟨cyclicGNSAutomorphism ρ Ω hcyc α hα, j U,
        cyclicGNSAutomorphism_wot_continuous ρ Ω hcyc α hα,
        cyclicGNSAutomorphism_state ρ Ω hcyc α hα,
        (fun T hT => cyclicGNSAutomorphism_fixed ρ Ω hcyc α hα Q
          (fun a ha => hfix ha) T
          ((operatorBicommutant_membership (Q.map ρ) T.val).mp hT)),
        (fun T hT => by
          simpa only [cyclicGNSAutomorphism_apply, ContinuousLinearMap.sub_apply,
            LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
            cyclicAutomorphismUnitary_symm_vacuum] using hclose T.val ⟨T, hT, rfl⟩),
        (match hhit with
        | ⟨b, hb, he⟩ => ⟨j b, represented_mem_subalgebra_bicommutant ρ A hb, by
            simpa only [j, cyclicGNSAutomorphism_on_represented] using he⟩),
        (by simpa only [map_mul, map_star, map_one] using congrArg j hU),
        (by simpa only [map_mul, map_star, map_one] using congrArg j hU'),
        (cyclicGNS_implementer_norm ρ u).trans_lt hsmall,
        fun T hT => Subtype.ext (cyclicGNSAutomorphism_inner ρ Ω hcyc α hα E u
          (fun a ha => hinner ha) T
          ((operatorBicommutant_membership (E.map ρ) T.val).mp hT))⟩

theorem caap_to_relativeVectorAAP
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (A Q : StarSubalgebra ℂ B)
    (h : RelativeNormCAAP (fun a => inner ℂ Ω (ρ a Ω)) A Q) :
    RelativeVectorAAP Ω (operatorBicommutant ρ.range).toStarSubalgebra
      (operatorBicommutant (A.map ρ)).toStarSubalgebra
      (operatorBicommutant (Q.map ρ)).toStarSubalgebra :=
  relativeVectorAAPWithImplementation_forget
    (caap_to_relativeVectorAAPWithImplementation ρ Ω hcyc A Q ⊥
      (relativeNormCAAP_withImplementation_bot _ A Q h))

theorem relativeNormCAAP_gns_passage
    (τ : B → ℂ) (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (hstate : ∀ a, inner ℂ Ω (ρ a Ω) = τ a)
    (A Q : StarSubalgebra ℂ B) (h : RelativeNormCAAP τ A Q) :
    RelativeVectorAAP Ω (operatorBicommutant ρ.range).toStarSubalgebra
      (operatorBicommutant (A.map ρ)).toStarSubalgebra
      (operatorBicommutant (Q.map ρ)).toStarSubalgebra :=
  caap_to_relativeVectorAAP ρ Ω hcyc A Q ((funext hstate).symm ▸ h)

theorem relativeNormCAAPWithImplementation_gns_passage
    (τ : B → ℂ) (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
    (hstate : ∀ a, inner ℂ Ω (ρ a Ω) = τ a)
    (A Q E : StarSubalgebra ℂ B) (h : RelativeNormCAAPWithImplementation τ A Q E) :
    RelativeVectorAAPWithImplementation Ω
      (operatorBicommutant ρ.range).toStarSubalgebra
      (operatorBicommutant (A.map ρ)).toStarSubalgebra
      (operatorBicommutant (Q.map ρ)).toStarSubalgebra
      (operatorBicommutant (E.map ρ)).toStarSubalgebra :=
  caap_to_relativeVectorAAPWithImplementation ρ Ω hcyc A Q E ((funext hstate).symm ▸ h)

end CStarAbsorption
