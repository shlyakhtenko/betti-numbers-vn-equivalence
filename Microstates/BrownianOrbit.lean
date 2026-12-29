import Microstates.FreeTranslate
import Microstates.BrownianGrid
import Microstates.NoiseGenerators

namespace Microstates.BrownianOrbit
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

local notation "τ" => (state (H G))
variable {I : Type}

def act (g : G) := Unitary.conjStarAlgAut ℂ (Alg (H G)) (regular (H G) (base G g))

theorem formula (g : G) (x : Alg (H G)) :
    act G g x = image G g * x * image G g⁻¹ := by
  rw [← NoiseHost.inv]
  rfl

theorem trace (g : G) (x : Alg (H G)) :
    (state (H G)).positiveMap (act G g x) = (state (H G)).positiveMap x := by
  rw [formula,(state (H G)).tracial,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

def orbit (x : I → Alg (H G)) (p : G × I) := act G p.1 (x p.2)

theorem lift {A : Type} [CStarAlgebra A] (f : A ≃⋆ₐ[ℂ] A) (a z : A)
    (h : z ∈ StarAlgebra.adjoin ℂ ({f a} : Set A)) :
    ∃ b ∈ StarAlgebra.adjoin ℂ ({a} : Set A), f b = z := by
  have le : StarAlgebra.adjoin ℂ ({f a} : Set A) ≤ (StarAlgebra.adjoin ℂ ({a} : Set A)).map f := by
    apply StarAlgebra.adjoin_le
    exact Set.singleton_subset_iff.mpr (StarSubalgebra.mem_map.mpr
      ⟨a,StarAlgebra.subset_adjoin ℂ {a} (Set.mem_singleton _),rfl⟩)
  exact StarSubalgebra.mem_map.mp (le h)

theorem free (x : I → Alg (H G))
    (h : Free (state (H G)).positiveMap.toLinearMap (TimeRestriction.sides (pieces G none) x)) :
    Free (state (H G)).positiveMap.toLinearMap (TimeRestriction.sides ⊥ (orbit G x)) := by
  classical
  refine FreeTranslate.free (image G) (D := TimeRestriction.sides (pieces G none) x)
    (NoiseGenerators.base_mem G) (fun g hg => (reg G g).trans (if_neg hg)) h
    (state (H G)).normalized rfl ?_
  intro g i y hy ty
  obtain ⟨a,ha,rfl⟩ := lift (act G g) (x i) y hy
  exact ⟨a,ha,(trace G g a).symm.trans ty,formula G g a⟩

theorem wick (g : G) (x : Alg (H G)) (n : ℕ) :
    WickChain.wick (act G g x) n = act G g (WickChain.wick x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [WickChain.wick]
  | one => rfl
  | more n ih ih' => simp only [WickChain.wick,ih',ih,map_sub,map_mul]

theorem law (g : G) (x : Alg (H G)) (h : WickChain.Standard (state (H G)).positiveMap.toLinearMap x) :
    WickChain.Standard (state (H G)).positiveMap.toLinearMap (act G g x) := by
  intro n
  rw [wick]
  exact (trace G g _).trans (h n)

end
end Microstates.BrownianOrbit
