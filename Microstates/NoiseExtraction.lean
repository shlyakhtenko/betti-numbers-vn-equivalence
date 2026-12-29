import Microstates.FrameAdjoint
import Microstates.GroupRotation

namespace Microstates.NoiseExtraction
open FrameAdjoint PositiveMatrix Complementation DiagonalNoise SignedFrame GroupWords
open JacobianSecant FoxSpectral
open scoped InnerProductSpace ComplexOrder
attribute [local instance] Microstates.Regular.regularAction
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A) (S : Fin (m+m) → A)
    (L : W G (m+m) →ₗᵢ[ℂ] φ.GNS)
    (he : ∀ i, L (basic i) = frame φ ht q u S i)

include he in
theorem equivariant (hu : ∀ a, star (u a) = u a⁻¹) (i : Fin (m+m)) (a : G) (y : φ.GNS) :
    get L i (rotate φ ht u a y) = a • get L i y := by
  apply lp.ext
  funext h
  change get L i (rotate φ ht u a y) h = leftRegular a (get L i y) h
  rw [leftRegular_apply,coeff,coeff,he,he,GroupRotation.dual φ ht u hu]
  have sm (v : φ.GNS) : rotate φ ht u a⁻¹ (SignedGram.c • v) =
      SignedGram.c • rotate φ ht u a⁻¹ v := by simp only [rotate,map_smul]
  simp only [frame,sm,GroupRotation.mul]

include he in
theorem extract (i j : Fin (m+m)) :
    get L i (direction φ ht q u (lift φ S) j) = basis G (m+m) i j := by
  have h := he (j,1)
  simp only [frame,GroupRotation.unit] at h
  rw [recover L _ _ h i,basic,basis]
  by_cases hij : i = j
  · subst j
    rfl
  · rw [PiLp.single_eq_of_ne _ hij,PiLp.single_eq_of_ne _ (Ne.symm hij)]

end
end Microstates.NoiseExtraction
