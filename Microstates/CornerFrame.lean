import Microstates.CornerJet

namespace Microstates.CornerFrame
open ProjectionCorner CornerTrace CornerJet CStarAbsorption MatrixFrame CutJet CutCovariance
  MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (s : Support A) (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)

theorem adjoint (X : ℕ → A) (sa : ∀ n, star (X n) = X n) (n : ℕ) :
    star (family s τ X n) = family s τ X n := by
  apply Subtype.ext
  change star ((scale s τ : ℂ)⁻¹ • (s.p*X n*s.p)) = (scale s τ : ℂ)⁻¹ • (s.p*X n*s.p)
  simp [star_mul,star_smul,s.adj,sa,mul_assoc]

theorem extract (hp : s.p ∈ B) (fr : Frame τ B) :
    ∃ Y : ℕ → space s, (∀ n, IsSelfAdjoint (Y n)) ∧
      (∀ n, WickChain.Standard (state s τ).positiveMap.toLinearMap (Y n)) ∧
      FreeConjugation.Free (state s τ).positiveMap.toLinearMap (WickSpan.sides (base s B hp) Y) ∧
      Frame τ (StarAlgebra.adjoin ℂ (insert (Y 0).val (B : Set A))) := by
  obtain ⟨X,law,sa,gen⟩ := fr
  have L := CornerJet.law s τ hp X law
  have a := adjoint s τ X sa
  refine ⟨family s τ X,a,HigherWick.standard (state s τ).normalized (base s B hp).one_mem L,
    WickOutput.free (state s τ).normalized (state s τ).tracial a L,?_⟩
  have nz : (scale s τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos s τ).ne'
  have eq : StarAlgebra.adjoin ℂ (insert (family s τ X 0).val (B : Set A)) =
      CornerLaw.enlarged s.p B X := by
    apply le_antisymm
    · apply StarAlgebra.adjoin_le
      rintro _ (rfl|h)
      · exact (CornerLaw.enlarged s.p B X).smul_mem
          (StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)) (scale s τ : ℂ)⁻¹
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr h)
    · apply StarAlgebra.adjoin_le
      rintro _ (rfl|h)
      · let M := StarAlgebra.adjoin ℂ (insert (family s τ X 0).val (B : Set A))
        have h : (scale s τ : ℂ)⁻¹ • CornerShift.cut s.p (X 0) ∈ M :=
          StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)
        simpa only [smul_inv_smul₀ nz] using M.smul_mem h (scale s τ : ℂ)
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr h)
  rw [eq]
  exact CornerLaw.preserve τ s.idem hp s.adj sa law gen

end
end Microstates.CornerFrame
