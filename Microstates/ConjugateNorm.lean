import Microstates.CyclicCancellation
import Microstates.DiagonalNorm
import Microstates.WordFlow

namespace Microstates.ConjugateNorm
open CStarAbsorption FreeConjugation WordFlow CocycleDerivative RealCocycle Complementation
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {G A : Type*} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (u : G →* A) (hu : ∀ g, star (u g) = u g⁻¹)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

include hu in
theorem right (a : A) (g : G) : ‖J (a*u g)‖ = ‖J a‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  have e : τ.positiveMap (star (a * u g) * (a * u g)) = τ.positiveMap (star a * a) := by
    rw [star_mul,hu,mul_assoc,τ.tracial, mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) e

include hu in
theorem conjugate (s : A) (g : G) : ‖J (u g*s*u g⁻¹)‖ = ‖J s‖ := by
  rw [right τ u hu]
  exact left_unitary τ _ (show u g ∈ unitary A from
    ⟨by rw [hu,← map_mul,inv_mul_cancel,map_one],by rw [hu,← map_mul,mul_inv_cancel,map_one]⟩) _

variable (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g) = 0)
    {s : A} (hs : s ∈ B (some ())) (ts : τ.positiveMap s = 0)
include hu hf hm hg hs ts

theorem orthogonal (i j : G) (ne : i ≠ j) :
    ⟪J (u i*s*u i⁻¹),J (u j*s*u j⁻¹)⟫_ℂ = 0 := by
  rw [traceHilbertInclusion_inner]
  change τ.positiveMap _ = 0
  simp only [star_mul,hu,inv_inv,mul_assoc]
  rw [τ.tracial]
  simp only [mul_assoc]
  rw [← map_mul,← mul_assoc (u i⁻¹),← map_mul]
  have t : τ.positiveMap (star s) = 0 := by rw [map_star,ts,star_zero]
  exact hf (.cons (show star s ∈ B (some ()) from star_mem hs) t (by decide)
    (.cons (hm _) (hg _ (mt inv_mul_eq_one.mp ne)) (by decide)
      (.cons hs ts (by decide) (.single (hm _) (hg _ (mt inv_mul_eq_one.mp ne.symm))))))

theorem norm {v : GroupHilbert G} (hv : finite v) (g : G) :
    ‖J (diagonal u s v * u g)‖ = ‖J s‖ * ‖v‖ := by
  rw [right τ u hu]
  exact DiagonalNorm.estimate u s J hv _ (norm_nonneg _)
    (orthogonal τ u hu B hf hm hg hs ts) (conjugate τ u hu s)

theorem error {v : GroupHilbert G} (hv : finite v) (g : G) :
    ‖J (diagonal u s v * u g - s * u g)‖ = ‖J s‖ * ‖v - groupDelta 1‖ := by
  obtain ⟨h,e⟩ := DiagonalNorm.sub_delta u s hv
  rw [← sub_mul,← e]
  exact norm τ u hu B hf hm hg hs ts h g

end
end Microstates.ConjugateNorm
