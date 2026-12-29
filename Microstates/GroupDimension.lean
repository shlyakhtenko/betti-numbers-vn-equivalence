import Microstates.SoficApprox
import Microstates.DimensionLaw
import Microstates.GroupTower
import Microstates.CanonicalTrace

namespace Microstates.GroupDimension
open CStarAbsorption Complementation CanonicalTrace CutColumn TracialAction
open MicrostateProfile DimensionLower
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
local instance (G : Type) [Group G] :
    IsClosed ((groupVonNeumannAlgebra G).toStarSubalgebra : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra G)
local instance (G : Type) [Group G] : StarOrderedRing ((groupVonNeumannAlgebra G).toStarSubalgebra) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra G)

theorem faithful {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) : Function.Injective (embed τ.positiveMap) := by
  intro x y h
  apply sub_eq_zero.mp
  apply τ.faithful
  rw [← RightAction.inner_embed,map_sub,h,sub_self,inner_zero_left]

def left (G : Type) [Group G] : G →* ((groupVonNeumannAlgebra G).toStarSubalgebra) where
  toFun := unit
  map_one' := Subtype.ext leftRegularOperator_one
  map_mul' x y := (CutPair.mul x y).symm

variable {G : Type} [Group G] [DecidableEq G] {m : ℕ} (q : FreeGroup (Fin m) →* G)

def models := microstates (state G).positiveMap.toLinearMap (X (left G) q)
  (Jung.cutoff (X (left G) q))

def Admissible := Approximable (state G).positiveMap.toLinearMap (X (left G) q)
  (Jung.cutoff (X (left G) q))

def value (h : Admissible q) :=
  Jung.deltaZero (state G).positiveMap.toLinearMap (X (left G) q) h

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (u : G →* A) (hφ : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hf : Function.Injective (embed φ)) (inv : ∀ g, star (u g) = u g⁻¹)
    (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)

include hφ ht hf inv reg in
theorem spaces : models q = microstates φ.toLinearMap (X u q) (Jung.cutoff (X u q)) := by
  apply DimensionLaw.spaces hφ (state G).normalized ht (state G).tracial hf
    (faithful (state G)) (CartesianTuple.symmetric _) (CartesianTuple.symmetric _)
  exact RegularMoments.law φ.toLinearMap (state G).positiveMap.toLinearMap u (left G)
    (generatorsOf q) inv CutPair.inv (fun g => (groupVectorFunctional_regular g).trans (reg g).symm)

include hφ ht hf inv reg in
theorem same (h : Admissible q) (k : Approximable φ.toLinearMap (X u q) (Jung.cutoff (X u q))) :
    value q h = Jung.deltaZero φ.toLinearMap (X u q) k := by
  unfold value
  rw [Jung.deltaZero_eq,Jung.deltaZero_eq]
  unfold MicrostateProfile.dimension profile
  rw [← spaces q φ u hφ ht hf inv reg]
  rfl

theorem of_sofic (hG : Sofic.IsSofic G) : Admissible q :=
  SoficApprox.generators (state G).positiveMap.toLinearMap (left G) CutPair.inv
    groupVectorFunctional_regular hG q

open Filter Topology MatrixTower QuotientLift
open scoped ProductOrder

theorem of_embedding {R U : Type} [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R] {τ : R →ₚ[ℂ] ℂ}
    (D : Tower τ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (p : Seq R →⋆ₐ[ℂ] U) (hp : Function.Surjective p)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (p z))))
    (π : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] U)
    (hπ : ∀ a, σ (π a) = groupVectorFunctional a.val) : Admissible q :=
  GroupTower.generators (state G).positiveMap.toLinearMap (left G) CutPair.inv
    groupVectorFunctional_regular D tr f p hp σ hu π hπ q

include hφ ht hf inv reg in
theorem transfer (h : Admissible q) :
    Approximable φ.toLinearMap (X u q) (Jung.cutoff (X u q)) := by
  unfold Approximable
  rw [← spaces q φ u hφ ht hf inv reg]
  exact h

end
end Microstates.GroupDimension
