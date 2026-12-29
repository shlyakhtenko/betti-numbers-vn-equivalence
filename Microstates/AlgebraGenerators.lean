import Microstates.AlgebraChange
import Microstates.GroupAlgebraValue
import Microstates.OrbitGroup

namespace Microstates.AlgebraGenerators
open CStarAbsorption CanonicalTrace Complementation StageIdentification DimensionLower
  GroupDimension MicrostateProfile
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {G : Type} [Group G] {m n : ℕ}

/-- Equality of algebraic spans, with no topological closure. -/
def Generates (Y : Fin n → Alg G) : Prop :=
  (∀ j, IsSelfAdjoint (Y j)) ∧
  (Algebra.adjoin ℂ (Set.range Y)).toSubmodule =
    Submodule.span ℂ (Set.range (GroupDimension.left G))

theorem canonical (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q) :
    Generates (X (GroupDimension.left G) q) := by
  refine ⟨CartesianTuple.symmetric _,?_⟩
  let u := GroupDimension.left G
  have eq : (Algebra.adjoin ℂ (Set.range u)).toSubmodule =
      Submodule.span ℂ (Set.range u) := by
    rw [Algebra.adjoin_eq_span]
    let S : Submonoid (Alg G) := {
      carrier := Set.range u
      one_mem' := ⟨1,map_one u⟩
      mul_mem' := by
        rintro _ _ ⟨g,rfl⟩ ⟨k,rfl⟩
        exact ⟨g*k,map_mul u g k⟩ }
    have e : Submonoid.closure (Set.range u) = S :=
      le_antisymm (Submonoid.closure_le.mpr (fun _ h => h))
        (fun _ h => Submonoid.subset_closure h)
    rw [e]
    rfl
  rw [← eq]
  apply congrArg Subalgebra.toSubmodule
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    let z := fun i => u (q (FreeGroup.of i))
    apply VelocityPair.mem (Algebra.adjoin ℂ (Set.range u)).toSubmodule
      (z := z) (w := fun i => star (z i)) _ _ i
    · exact fun _ => Algebra.subset_adjoin (Set.mem_range_self _)
    · intro j
      dsimp only [z,u]
      rw [show star (GroupDimension.left G (q (FreeGroup.of j))) =
        GroupDimension.left G ((q (FreeGroup.of j))⁻¹) from CutPair.inv _]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
  · apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact CartesianTuple.generates u CutPair.inv q hq g

abbrev tau (G : Type) [Group G] := (state G).positiveMap.toLinearMap

variable {Y : Fin n → Alg G} {Z : Fin m → Alg G}

theorem same (hy : Generates Y) (hz : Generates Z) :
    Algebra.adjoin ℂ (Set.range Y) = Algebra.adjoin ℂ (Set.range Z) := by
  ext x
  change x ∈ (Algebra.adjoin ℂ (Set.range Y)).toSubmodule ↔
    x ∈ (Algebra.adjoin ℂ (Set.range Z)).toSubmodule
  rw [hy.2,hz.2]

theorem change (hy : Generates Y) (hz : Generates Z)
    (a : Approximable (tau G) Y (Jung.cutoff Y)) :
    ∃ b : Approximable (tau G) Z (Jung.cutoff Z),
      Jung.deltaZero (tau G) Y a = Jung.deltaZero (tau G) Z b := by
  have h := AlgebraChange.models (state G).normalized (state G).tracial hy.1 hz.1
    (same hy hz) a
  exact ⟨h,AlgebraChange.invariant (state G).normalized (state G).tracial hy.1 hz.1
    (same hy hz) a h⟩

def values (G : Type) [Group G] : Set ℝ :=
  {r | ∃ (k : ℕ) (W : Fin k → Alg G), Generates W ∧
    ∃ h : Approximable (tau G) W (Jung.cutoff W), Jung.deltaZero (tau G) W h = r}

def delta (G : Type) [Group G] := sSup (values G)

theorem singleton (hy : Generates Y) (a : Approximable (tau G) Y (Jung.cutoff Y)) :
    values G = {Jung.deltaZero (tau G) Y a} := by
  ext r
  constructor
  · rintro ⟨_,W,hw,b,rfl⟩
    exact (change hw hy b).choose_spec
  · rintro (rfl : r = Jung.deltaZero (tau G) Y a)
    exact ⟨_,Y,hy,a,rfl⟩

variable [DecidableEq G] [Infinite G] [Group.FG G] [Group.IsFinitelyPresented G]
    (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q)
    (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹) (h : Admissible q)
include hq sym h

theorem formula : value q h = delta G ∧ delta G = 1 + Betti.betaOne G := by
  rw [delta,singleton (canonical q hq) h,csSup_singleton]
  exact ⟨rfl,TheoremC.equality q hq sym h⟩

theorem arbitrary (hy : Generates Y) :
    ∃ a : Approximable (tau G) Y (Jung.cutoff Y),
      Jung.deltaZero (tau G) Y a = delta G ∧ delta G = 1 + Betti.betaOne G := by
  obtain ⟨a,ha⟩ := change (canonical q hq) hy h
  exact ⟨a,ha.symm.trans (formula q hq sym h).1,(formula q hq sym h).2⟩

end
end Microstates.AlgebraGenerators
