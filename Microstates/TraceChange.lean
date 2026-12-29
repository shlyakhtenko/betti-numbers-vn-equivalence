import Microstates.TraceBlend
import Microstates.TraceMixture

namespace Microstates.TraceChange
open CStarAbsorption TraceDomination TraceMixture OrbitRate
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local notation "A" => N.toStarSubalgebra
local instance (V : VonNeumannAlgebra H) : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem transfer (fd : FiniteDimensional ℂ (Subalgebra.center ℂ A))
    {n : ℕ} (X : Fin n → A) (models : ∀ η : FaithfulTracialState A, Models X η.positiveMap.toLinearMap)
    (φ ψ : FaithfulTracialState A) (hφ : Bounded φ.positiveMap.toLinearMap X) :
    Bounded ψ.positiveMap.toLinearMap X := by
  have bound := TraceDomination.compare N fd (TraceBlend.law φ) (TraceBlend.law ψ)
  obtain ⟨a,ha,hb,η,mix⟩ := TraceBlend.split φ ψ bound
  exact TraceMixture.transfer X ha hb.le mix (models η) hφ

theorem iff_of_models (fd : FiniteDimensional ℂ (Subalgebra.center ℂ A))
    {n : ℕ} (X : Fin n → A) (models : ∀ η : FaithfulTracialState A, Models X η.positiveMap.toLinearMap)
    (φ ψ : FaithfulTracialState A) :
    Bounded φ.positiveMap.toLinearMap X ↔ Bounded ψ.positiveMap.toLinearMap X :=
  ⟨transfer N fd X models φ ψ,transfer N fd X models ψ φ⟩

end Microstates.TraceChange
