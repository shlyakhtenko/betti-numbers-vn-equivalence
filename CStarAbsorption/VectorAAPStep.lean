import CStarAbsorption.RelativeVectorAAP
import CStarAbsorption.VectorStateHomIsometry
import CStarAbsorption.UnitarySubdivision

/-! Protected corrections in the vector-L2 AAP construction. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operatorWOTContinuous_comp (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (f g : M → M) (hf : OperatorWOTContinuous M f) (hg : OperatorWOTContinuous M g) :
    OperatorWOTContinuous M (f ∘ g) :=
  hf.comp (hg.subtype_mk (fun x => (g ⟨x.val.toCLM, x.property⟩).property))

theorem vectorStateEquiv_norm (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (α : M ≃⋆ₐ[ℂ] M)
    (htrace : ∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω)) (a : M) :
    ‖(α a).val Ω‖ = ‖a.val Ω‖ :=
  vectorStateHom_norm M Ω Ω (M.subtype.comp (α : M →⋆ₐ[ℂ] M)) htrace a

theorem relativeVectorAAPWithImplementation_step (M : VonNeumannAlgebra H) (Ω : H)
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H))
    (h : RelativeVectorAAPWithImplementation Ω M.toStarSubalgebra N Q E)
    (α : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra) (U : M.toStarSubalgebra)
    (hα : OperatorWOTContinuous M.toStarSubalgebra α)
    (hUl : star U * U = 1) (hUr : U * star U = 1)
    (htrace : ∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω))
    (hfix : ∀ a : M.toStarSubalgebra, a.val ∈ Q → α a = a)
    (himpl : ∀ a : M.toStarSubalgebra, a.val ∈ E → α a = U * a * star U)
    (F : Set M.toStarSubalgebra) (hF : F.Finite) (hFN : ∀ a ∈ F, a.val ∈ N)
    (z : M.toStarSubalgebra) (η ε κ : ℝ) (hη : 0 < η) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ γ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra, ∃ W : M.toStarSubalgebra,
      OperatorWOTContinuous M.toStarSubalgebra γ ∧
      (∀ a, inner ℂ Ω ((γ a).val Ω) = inner ℂ Ω (a.val Ω)) ∧
      (∀ a : M.toStarSubalgebra, a.val ∈ Q → γ a = a) ∧
      (∀ a ∈ F, ‖((γ a).val - (α a).val) Ω‖ < η) ∧
      (∃ b : M.toStarSubalgebra, b.val ∈ N ∧ ‖((γ b).val - z.val) Ω‖ < ε) ∧
      star W * W = 1 ∧ W * star W = 1 ∧ ‖W - U‖ < κ ∧
      ∀ a : M.toStarSubalgebra, a.val ∈ E → γ a = W * a * star W := by
  letI := vonNeumann_norm_isClosed M
  obtain ⟨β, V, hβ, hβtrace, hβfix, hβmove, ⟨b, hb, he⟩, hVl, hVr, hV, hi⟩ :=
    h F hF hFN (α.symm z) η ε κ hη hε hκ
  refine ⟨β.trans α, α V * U, operatorWOTContinuous_comp M.toStarSubalgebra α β hα hβ,
    (fun a => (htrace (β a)).trans (hβtrace a)),
    (fun a ha => by change α (β a) = a; rw [hβfix a ha]; exact hfix a ha),
    ?_, ⟨b, hb, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hn := vectorStateEquiv_norm M.toStarSubalgebra Ω α htrace (β a - a)
    simpa only [map_sub] using hn.trans_lt (hβmove a ha)
  · have hn := vectorStateEquiv_norm M.toStarSubalgebra Ω α htrace (β b - α.symm z)
    simpa only [map_sub, StarAlgEquiv.apply_symm_apply] using hn.trans_lt he
  · rw [star_mul, mul_assoc, ← mul_assoc (star (α V)),
      ← map_star, ← map_mul, hVl, map_one, one_mul, hUl]
  · rw [star_mul, mul_assoc, ← mul_assoc U, hUr, one_mul, ← map_star,
      ← map_mul, hVr, map_one]
  · have heq : α V * U - U = (α V - 1) * U := by noncomm_ring
    rw [heq, CStarRing.norm_mul_mem_unitary _
      (show U ∈ unitary M.toStarSubalgebra from ⟨hUl, hUr⟩),
      ← map_one α, ← map_sub, StarAlgEquiv.norm_map]
    exact hV
  · intro a ha
    change α (β a) = _
    rw [hi a ha, map_mul, map_mul, map_star, himpl a ha, star_mul]
    simp only [mul_assoc]

end CStarAbsorption
