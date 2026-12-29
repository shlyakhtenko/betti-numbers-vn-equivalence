import CStarAbsorption.VonNeumannMonotoneLimits
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-! The inherited operator order on a von Neumann algebra is its star order. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vonNeumann_norm_isClosed (N : VonNeumannAlgebra H) :
    IsClosed (N.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  change IsClosed (N : Set (H →L[ℂ] H))
  rw [← N.centralizer_centralizer]
  exact Set.isClosed_centralizer _

theorem vonNeumann_sqrt_mem (N : VonNeumannAlgebra H) (a : H →L[ℂ] H) (ha : a ∈ N) (hpos : 0 ≤ a) :
    CFC.sqrt a ∈ N := by
  letI := vonNeumann_norm_isClosed N
  rw [CFC.sqrt_eq_real_sqrt a hpos]
  exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (s := N.toStarSubalgebra) ha

theorem vonNeumannStarOrderedRing (N : VonNeumannAlgebra H) :
    StarOrderedRing N.toStarSubalgebra := by
  apply StarOrderedRing.of_nonneg_iff'
  · intro x y h z
    change z.val + x.val ≤ z.val + y.val
    simpa only [add_comm] using add_le_add_left (show x.val ≤ y.val from h) z.val
  · intro a
    constructor
    · intro ha
      refine ⟨⟨CFC.sqrt a.val, vonNeumann_sqrt_mem N a.val a.property ha⟩, ?_⟩
      apply Subtype.ext
      change a.val = star (CFC.sqrt a.val) * CFC.sqrt a.val
      rw [(CFC.sqrt_nonneg a.val).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a.val ha]
    · rintro ⟨b, rfl⟩
      exact star_mul_self_nonneg b.val

end CStarAbsorption
