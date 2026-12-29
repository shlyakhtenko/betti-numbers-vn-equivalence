import CStarAbsorption.ConcreteFactors

/-! # Realization independence of the concrete semicircular extension -/
namespace CStarAbsorption

noncomputable def starSubalgebraCongr
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {S T : StarSubalgebra ℂ A} (h : S = T) : S ≃⋆ₐ[ℂ] T :=
  StarAlgEquiv.ofBijective (StarSubalgebra.inclusion h.le)
    ⟨StarSubalgebra.inclusion_injective h.le,
      fun a => ⟨⟨a, h.symm.le a.property⟩, rfl⟩⟩

theorem starSubalgebraCongr_apply
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {S T : StarSubalgebra ℂ A} (h : S = T) (a : S) :
    (starSubalgebraCongr h a : A) = (a : A) := rfl

theorem starSubalgebraCongr_symm_apply
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {S T : StarSubalgebra ℂ A} (h : S = T) (a : T) :
    ((starSubalgebraCongr h).symm a : A) = (a : A) :=
  (starSubalgebraCongr_apply h _).symm.trans
    (congrArg Subtype.val ((starSubalgebraCongr h).apply_symm_apply a))

theorem represented_cyclicity_mono
    {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    {S T : StarSubalgebra ℂ A} (hST : S ≤ T)
    (hd : DenseRange (cyclicEvaluation (ρ.comp S.subtype).toAlgHom Ω)) :
    DenseRange (cyclicEvaluation (ρ.comp T.subtype).toAlgHom Ω) := by
  apply hd.mono
  rintro ξ ⟨a, rfl⟩
  exact ⟨⟨a, hST a.property⟩, rfl⟩

theorem represented_range_congr
    {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {S T : StarSubalgebra ℂ A} (h : S = T) :
    (ρ.comp S.subtype).range = (ρ.comp T.subtype).range := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, h ▸ a.property⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, h.symm ▸ a.property⟩, rfl⟩

/-- Identify the concrete extension with any faithful free cyclic realization of
its group and semicircle interval factors. -/
noncomputable def modelFreeClosureEquiv (G : Type) [Group G]
    {B K : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ∀ b, ModelFactor G b →⋆ₐ[ℂ] B) (ψ : B →ₗ[ℂ] ℂ)
    (hψ : ψ 1 = 1)
    (hm : ∀ b a, ψ (g b a) = modelFactorState G b a)
    (hg : FreeFactorFamily (fun b => (g b).range.toSubalgebra) ψ)
    (hfaith : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ξ : K)
    (hstate : ∀ b, inner ℂ Ξ (σ b Ξ) = ψ b)
    (hcyclic : DenseRange (cyclicEvaluation
      (σ.comp (StarAlgebra.adjoin ℂ {a | ∃ b, a ∈ (g b).range}).subtype).toAlgHom Ξ)) :
    extensionAlgebra G ≃⋆ₐ[ℂ]
      (σ.comp (StarAlgebra.adjoin ℂ {a | ∃ b, a ∈ (g b).range}).subtype).range.topologicalClosure := by
  let f := modelFactorInclusion G
  have hr : (pairedFirst f g).range = modelGeneratedFactors G := pairedFirst_range f g
  have hdρ : DenseRange (cyclicEvaluation
      ((extensionAlgebra G).subtype.comp (pairedFirst f g).range.subtype).toAlgHom (vacuum G)) := by
    exact represented_cyclicity_mono (extensionAlgebra G).subtype (vacuum G) hr.symm.le
      (modelGeneratedRepresentation_cyclic G)
  have hdσ : DenseRange (cyclicEvaluation
      (σ.comp (pairedSecond f g).range.subtype).toAlgHom Ξ) := by
    exact represented_cyclicity_mono σ Ξ (pairedSecond_range f g).symm.le hcyclic
  have he := freePairedClosureEquiv f g (extensionState G).toLinearMap ψ
    (extensionState_one G) hψ
    (fun b a => (modelFactorInclusion_state G b a).trans (hm b a).symm)
    (modelFactorInclusion_free G) hg (fun a => extensionState_faithful a) hfaith
    (extensionAlgebra G).subtype σ (vacuum G) Ξ (fun _ => rfl) hstate hdρ hdσ
  have hclosure :
      ((extensionAlgebra G).subtype.comp (pairedFirst f g).range.subtype).range.topologicalClosure =
        extensionAlgebra G := by
    rw [represented_range_congr (extensionAlgebra G).subtype hr]
    exact modelGeneratedRepresentation_closure G
  have hright := congrArg StarSubalgebra.topologicalClosure
    (represented_range_congr σ (pairedSecond_range f g))
  exact (starSubalgebraCongr hclosure).symm.trans (he.trans (starSubalgebraCongr hright))

end CStarAbsorption
