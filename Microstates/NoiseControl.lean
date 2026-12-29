import Microstates.ConjugateLap
import Microstates.NoiseCovariance
import Microstates.WickPacking

namespace Microstates.NoiseControl
open ConjugateLap FreeConjugation DifferenceSpectrum
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] {m : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A)

variable [PartialOrder A] [DecidableEq G] [Infinite G]
theorem control (φ : A →ₚ[ℂ] ℂ) (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hq : Function.Surjective q) (hu : ∀ g, star (u g) = u g⁻¹)
    (hr : ∀ g, φ (u g) = if g = 1 then 1 else 0)
    {D : Option ℕ → StarSubalgebra ℂ A} (hf : Free φ.toLinearMap D)
    (hb : ∀ g, u g ∈ D none) (S : A) (hs : S ∈ D (some 0))
    (hz : φ S = 0) (hv : φ (S*S) = 1) (hl : FoxSpectral.LogIntegrable G) :
    OrbitSpread.Control φ.toLinearMap (X q u) := by
  obtain ⟨B,_,hp⟩ := support q hq
  refine CommPolynomial.control _ _ h1 hp (hl 1 m (diff q)) (DifferenceGram.mass q) ?_
  have hf' := WickPacking.restrict_free φ hf 1
  have hs' : ∀ i : Fin 1, S ∈ D ((some i).map Fin.val) := by
    intro i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact hs
  apply ConjugateLap.moment q u S φ.toLinearMap hu
  · exact NoiseCovariance.covariance_of_free h1 ht hf' hs' (fun _ => hz) (fun _ => hv)
      (CartesianTuple.inside _ (fun _ => hb _))
  intro h
  rw [ConjugateLap.base,Y,NoiseCovariance.mixed (S := fun _ : Fin 1 => S) h1 ht hf'
    hs' (fun _ => hz) 0 0 (hb h) (hb h⁻¹)]
  change φ (u h) * (φ (u h⁻¹) * φ (S*S)) = _
  by_cases he : h = 1 <;> simp [hr,hv,he,h1]

end
end Microstates.NoiseControl
