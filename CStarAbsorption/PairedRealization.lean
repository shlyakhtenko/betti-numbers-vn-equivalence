import CStarAbsorption.FreeMomentUniqueness
import CStarAbsorption.CyclicComparison

/-! # Comparing realizations through paired factor images -/
namespace CStarAbsorption

variable {ι A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]

theorem centeredReducedWord_map (f : A →ₐ[ℂ] B)
    (S : ι → Subalgebra ℂ A) (T : ι → Subalgebra ℂ B) (ψ : B →ₗ[ℂ] ℂ)
    (hS : ∀ i a, a ∈ S i → f a ∈ T i)
    {j : Option ι} {x : A} (hx : CenteredReducedWord S (ψ.comp f.toLinearMap) j x) :
    CenteredReducedWord T ψ j (f x) := by
  induction hx with
  | nil => simpa only [map_one] using (CenteredReducedWord.nil (S := T) (φ := ψ))
  | cons i a ha hc hx hj ih =>
    simpa only [map_mul] using CenteredReducedWord.cons i (f a) (hS i a ha) hc ih hj

theorem freeFactorFamily_pullback (f : A →ₐ[ℂ] B)
    (S : ι → Subalgebra ℂ A) (T : ι → Subalgebra ℂ B) (ψ : B →ₗ[ℂ] ℂ)
    (hS : ∀ i a, a ∈ S i → f a ∈ T i) (hf : FreeFactorFamily T ψ) :
    FreeFactorFamily S (ψ.comp f.toLinearMap) := by
  intro i x hx
  exact hf i (f x) (centeredReducedWord_map f S T ψ hS hx)

variable [StarRing A] [StarRing B] [StarModule ℂ A] [StarModule ℂ B]
  {D : ι → Type*} [∀ i, Ring (D i)] [∀ i, Algebra ℂ (D i)] [∀ i, StarRing (D i)]
  (f : ∀ i, D i →⋆ₐ[ℂ] A) (g : ∀ i, D i →⋆ₐ[ℂ] B)

noncomputable def pairedFactor (i : ι) : Subalgebra ℂ (A × B) :=
  ((f i).prod (g i)).range.toSubalgebra

noncomputable def pairedAlgebra : StarSubalgebra ℂ (A × B) :=
  StarAlgebra.adjoin ℂ {x | ∃ i, x ∈ pairedFactor f g i}

theorem pairedAlgebra_toSubalgebra :
    (pairedAlgebra f g).toSubalgebra =
      Algebra.adjoin ℂ {x | ∃ i, x ∈ pairedFactor f g i} := by
  rw [pairedAlgebra, StarAlgebra.adjoin_toSubalgebra]
  congr 1
  apply Set.union_eq_left.mpr
  intro x hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, by simpa only [star_star] using (star_mem hi : star (star x) ∈ ((f i).prod (g i)).range)⟩

noncomputable def pairedFirst : pairedAlgebra f g →⋆ₐ[ℂ] A :=
  (StarAlgHom.fst ℂ A B).comp (pairedAlgebra f g).subtype

noncomputable def pairedSecond : pairedAlgebra f g →⋆ₐ[ℂ] B :=
  (StarAlgHom.snd ℂ A B).comp (pairedAlgebra f g).subtype

theorem paired_moments
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hm : ∀ i d, φ (f i d) = ψ (g i d))
    (hf : FreeFactorFamily (fun i => (f i).range.toSubalgebra) φ)
    (hg : FreeFactorFamily (fun i => (g i).range.toSubalgebra) ψ)
    {x : A × B} (hx : x ∈ Algebra.adjoin ℂ {x | ∃ i, x ∈ pairedFactor f g i}) :
    φ x.1 = ψ x.2 := by
  refine free_marginal_state_unique (pairedFactor f g)
    (φ.comp (AlgHom.fst ℂ A B).toLinearMap) (ψ.comp (AlgHom.snd ℂ A B).toLinearMap)
    hφ hψ ?_ ?_ ?_ hx
  · rintro i x ⟨d, rfl⟩
    exact hm i d
  · apply freeFactorFamily_pullback _ _ _ φ _ hf
    rintro i x ⟨d, rfl⟩
    exact ⟨d, rfl⟩
  · apply freeFactorFamily_pullback _ _ _ ψ _ hg
    rintro i x ⟨d, rfl⟩
    exact ⟨d, rfl⟩

theorem paired_projections_moments
    (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hm : ∀ i d, φ (f i d) = ψ (g i d))
    (hf : FreeFactorFamily (fun i => (f i).range.toSubalgebra) φ)
    (hg : FreeFactorFamily (fun i => (g i).range.toSubalgebra) ψ)
    (x : pairedAlgebra f g) : φ (pairedFirst f g x) = ψ (pairedSecond f g x) := by
  apply paired_moments f g φ ψ hφ hψ hm hf hg
  rw [← pairedAlgebra_toSubalgebra]
  exact x.property

noncomputable def pairedFactorElement (i : ι) (d : D i) : pairedAlgebra f g :=
  ⟨(f i d, g i d), StarAlgebra.subset_adjoin ℂ _ ⟨i, ⟨d, rfl⟩⟩⟩


theorem pairedFirst_range : (pairedFirst f g).range =
    StarAlgebra.adjoin ℂ {a | ∃ i, a ∈ (f i).range} := by
  have hr : (pairedFirst f g).range =
      (pairedAlgebra f g).map (StarAlgHom.fst ℂ A B) := by
    ext a
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [hr, pairedAlgebra, StarAlgHom.map_adjoin]
  congr 1
  ext a
  constructor
  · rintro ⟨x, ⟨i, d, hd⟩, hxa⟩
    exact ⟨i, d, (congrArg Prod.fst hd).trans hxa⟩
  · rintro ⟨i, d, rfl⟩
    exact ⟨(f i d, g i d), ⟨i, d, rfl⟩, rfl⟩

theorem pairedSecond_range : (pairedSecond f g).range =
    StarAlgebra.adjoin ℂ {a | ∃ i, a ∈ (g i).range} := by
  have hr : (pairedSecond f g).range =
      (pairedAlgebra f g).map (StarAlgHom.snd ℂ A B) := by
    ext a
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [hr, pairedAlgebra, StarAlgHom.map_adjoin]
  congr 1
  ext a
  constructor
  · rintro ⟨x, ⟨i, d, hd⟩, hxa⟩
    exact ⟨i, d, (congrArg Prod.snd hd).trans hxa⟩
  · rintro ⟨i, d, rfl⟩
    exact ⟨(f i d, g i d), ⟨i, d, rfl⟩, rfl⟩

variable (φ : A →ₗ[ℂ] ℂ) (ψ : B →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hm : ∀ i d, φ (f i d) = ψ (g i d))
    (hf : FreeFactorFamily (fun i => (f i).range.toSubalgebra) φ)
    (hg : FreeFactorFamily (fun i => (g i).range.toSubalgebra) ψ)
    (hfaithφ : ∀ a, φ (star a * a) = 0 ↔ a = 0)
    (hfaithψ : ∀ b, ψ (star b * b) = 0 ↔ b = 0)

/-- Freeness, equal marginals and faithfulness determine the algebraic image equivalence. -/
noncomputable def freePairedEquiv :
    (pairedFirst f g).range ≃⋆ₐ[ℂ] (pairedSecond f g).range :=
  faithfulRealizationEquiv (pairedFirst f g) (pairedSecond f g) φ ψ hfaithφ hfaithψ
    (fun p => paired_projections_moments f g φ ψ hφ hψ hm hf hg (star p * p))

theorem freePairedEquiv_evaluation (p : pairedAlgebra f g) :
    freePairedEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ
      ((pairedFirst f g).rangeRestrict p) = (pairedSecond f g).rangeRestrict p :=
  faithfulRealizationEquiv_apply (pairedFirst f g) (pairedSecond f g) φ ψ hfaithφ hfaithψ
    (fun p => paired_projections_moments f g φ ψ hφ hψ hm hf hg (star p * p)) p

theorem freePairedEquiv_factor (i : ι) (d : D i) :
    (freePairedEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ
      ((pairedFirst f g).rangeRestrict (pairedFactorElement f g i d)) : B) = g i d := by
  rw [freePairedEquiv_evaluation]
  rfl

theorem freePairedEquiv_preserves_state (a : (pairedFirst f g).range) :
    ψ (freePairedEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ a : B) = φ (a : A) := by
  obtain ⟨p, rfl⟩ := realization_range_surjective (pairedFirst f g) a
  rw [freePairedEquiv_evaluation]
  exact (paired_projections_moments f g φ ψ hφ hψ hm hf hg p).symm

/-- Free faithful cyclic realizations with equal marginals have isomorphic closed images. -/
noncomputable def freePairedClosureEquiv
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : H) (Ξ : K)
    (hρstate : ∀ a, inner ℂ Ω (ρ a Ω) = φ a)
    (hσstate : ∀ b, inner ℂ Ξ (σ b Ξ) = ψ b)
    (hdρ : DenseRange (cyclicEvaluation
      (ρ.comp (pairedFirst f g).range.subtype).toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation
      (σ.comp (pairedSecond f g).range.subtype).toAlgHom Ξ)) :
    (ρ.comp (pairedFirst f g).range.subtype).range.topologicalClosure ≃⋆ₐ[ℂ]
      (σ.comp (pairedSecond f g).range.subtype).range.topologicalClosure :=
  cyclicComparison_closureEquiv
    (freePairedEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ) Ω Ξ
    (ρ.comp (pairedFirst f g).range.subtype) (σ.comp (pairedSecond f g).range.subtype)
    hdρ hdσ (fun a => by
      change inner ℂ Ξ (σ _ Ξ) = inner ℂ Ω (ρ _ Ω)
      rw [hσstate, hρstate]
      exact freePairedEquiv_preserves_state f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ a)

theorem freePairedClosureEquiv_evaluation
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : H) (Ξ : K)
    (hρstate : ∀ a, inner ℂ Ω (ρ a Ω) = φ a)
    (hσstate : ∀ b, inner ℂ Ξ (σ b Ξ) = ψ b)
    (hdρ : DenseRange (cyclicEvaluation
      (ρ.comp (pairedFirst f g).range.subtype).toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation
      (σ.comp (pairedSecond f g).range.subtype).toAlgHom Ξ))
    (p : pairedAlgebra f g)
    (x : (ρ.comp (pairedFirst f g).range.subtype).range.topologicalClosure)
    (hx : (x : H →L[ℂ] H) = ρ (pairedFirst f g p)) :
    (freePairedClosureEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ
      ρ σ Ω Ξ hρstate hσstate hdρ hdσ x : K →L[ℂ] K) = σ (pairedSecond f g p) := by
  have hx' : x = ⟨ρ (pairedFirst f g p),
      subset_closure ⟨(pairedFirst f g).rangeRestrict p, rfl⟩⟩ := Subtype.ext hx
  rw [hx']
  have hs : ∀ a : (pairedFirst f g).range,
      inner ℂ Ξ (σ (freePairedEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ a) Ξ) =
        inner ℂ Ω (ρ a Ω) := by
    intro a
    rw [hσstate, hρstate]
    exact freePairedEquiv_preserves_state f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ a
  have he := cyclicComparison_closureEquiv_evaluation
    (freePairedEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ) Ω Ξ
    (ρ.comp (pairedFirst f g).range.subtype) (σ.comp (pairedSecond f g).range.subtype)
    hdρ hdσ hs ((pairedFirst f g).rangeRestrict p)
  rw [freePairedEquiv_evaluation] at he
  exact he

theorem freePairedClosureEquiv_state
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : H) (Ξ : K)
    (hρstate : ∀ a, inner ℂ Ω (ρ a Ω) = φ a)
    (hσstate : ∀ b, inner ℂ Ξ (σ b Ξ) = ψ b)
    (hdρ : DenseRange (cyclicEvaluation
      (ρ.comp (pairedFirst f g).range.subtype).toAlgHom Ω))
    (hdσ : DenseRange (cyclicEvaluation
      (σ.comp (pairedSecond f g).range.subtype).toAlgHom Ξ))
    (x : (ρ.comp (pairedFirst f g).range.subtype).range.topologicalClosure) :
    inner ℂ Ξ ((freePairedClosureEquiv f g φ ψ hφ hψ hm hf hg hfaithφ hfaithψ
      ρ σ Ω Ξ hρstate hσstate hdρ hdσ x : K →L[ℂ] K) Ξ) = inner ℂ Ω ((x : H →L[ℂ] H) Ω) := by
  unfold freePairedClosureEquiv
  apply cyclicComparison_closureEquiv_state

end CStarAbsorption
