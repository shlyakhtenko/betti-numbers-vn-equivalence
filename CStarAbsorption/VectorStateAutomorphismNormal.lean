import CStarAbsorption.CyclicGNSInclusion
import CStarAbsorption.VonNeumannStarOrder

/-! Vector-state-preserving automorphisms are spatial in a cyclic representation. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vectorStateAutomorphism_wot_continuous (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation M.toStarSubalgebra.subtype.toAlgHom Ω))
    (α : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
    (hα : ∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω)) :
    OperatorWOTContinuous M.toStarSubalgebra α := by
  letI := vonNeumann_norm_isClosed M
  let W := cyclicAutomorphismUnitary M.toStarSubalgebra.subtype Ω hcyc α hα
  have he (a : M.toStarSubalgebra) : W.conjStarAlgEquiv a.val = (α a).val :=
    cyclicAutomorphismUnitary_spatial M.toStarSubalgebra.subtype Ω hcyc α hα a
  have hc := (spatialWOT_continuous W).comp
    (continuous_subtype_val : Continuous
      (fun x : {T : H →WOT[ℂ] H // T.toCLM ∈ M.toStarSubalgebra} => x.val))
  exact hc.congr (fun x => congrArg ContinuousLinearMapWOT.ofCLM (he ⟨x.val.toCLM, x.property⟩))

end CStarAbsorption
