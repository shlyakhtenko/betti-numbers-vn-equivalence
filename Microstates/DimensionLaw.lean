import Microstates.LawNorm
import Microstates.Jung

/-! Equality of Jung's dimension across faithful tracial realizations,
including equality of the chosen operator norm cutoffs. -/
namespace Microstates.DimensionLaw
open scoped ComplexOrder
open TracialAction MicrostateProfile
noncomputable section
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : A →ₚ[ℂ] ℂ} {ψ : B →ₚ[ℂ] ℂ} {n : ℕ} {X : Fin n → A} {Y : Fin n → B}
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (ht : ∀ a b, φ (a*b) = φ (b*a)) (hs : ∀ a b, ψ (a*b) = ψ (b*a))
    (hf : Function.Injective (embed φ)) (hg : Function.Injective (embed ψ))
    (hx : ∀ j, IsSelfAdjoint (X j)) (hy : ∀ j, IsSelfAdjoint (Y j))
    (hlaw : ∀ w, ψ (word Y w) = φ (word X w))

include hφ hψ ht hs hf hg hx hy hlaw

theorem cutoff : Jung.cutoff Y = Jung.cutoff X := by
  have eq (j : Fin n) : ‖Y j‖ = ‖X j‖ := by
    have hpow (k : ℕ) : ψ ((Y j)^k) = φ ((X j)^k) := by
      simpa only [word,List.map_replicate,List.prod_replicate] using hlaw (List.replicate k j)
    exact le_antisymm (LawNorm.le hψ hφ ht hg (hx j) (hy j) hpow)
      (LawNorm.le hφ hψ hs hf (hy j) (hx j) (fun k => (hpow k).symm))
  apply congrArg (fun r : ℝ => 16+r)
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (eq i).le.trans (norm_le_pi_norm X i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (eq i).ge.trans (norm_le_pi_norm Y i))

theorem spaces :
    microstates ψ.toLinearMap Y (Jung.cutoff Y) =
      microstates φ.toLinearMap X (Jung.cutoff X) := by
  rw [cutoff hφ hψ ht hs hf hg hx hy hlaw]
  have h (w) : ψ.toLinearMap (word Y w) = φ.toLinearMap (word X w) := hlaw w
  funext t N
  simp only [microstates,h]

theorem dimension (h : Approximable φ.toLinearMap X (Jung.cutoff X))
    (k : Approximable ψ.toLinearMap Y (Jung.cutoff Y)) :
    Jung.deltaZero ψ.toLinearMap Y k = Jung.deltaZero φ.toLinearMap X h := by
  rw [Jung.deltaZero_eq,Jung.deltaZero_eq]
  unfold MicrostateProfile.dimension profile
  rw [spaces hφ hψ ht hs hf hg hx hy hlaw]

end
end Microstates.DimensionLaw
