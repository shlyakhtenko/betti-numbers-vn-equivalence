import Microstates.HistoryFree

namespace Microstates.BrownianLaw
open DrivingField
open HistoryGrid AdaptedLimit TimeRestriction TimePast
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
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
variable (G : Type) [Group G]

variable (m : ℕ) {a b : ℝ}

theorem scaled (ha : 0 ≤ a) (hb : a < b) (i : G × Fin m) :
    coord G b i - coord G a i = (Real.sqrt (b-a) : ℂ) • X G m a b i := by
  rw [coord,coord,← map_sub,BrownianNoise.scaled G i.2 ha hb,
    BrownianOrbit.formula,mul_smul_comm,smul_mul_assoc,← BrownianOrbit.formula,Complex.coe_smul]
  rfl

theorem law : IncrementLaw.Law (state (H G)).positiveMap.toLinearMap (past G m) (coord G (m := m)) := by
  refine ⟨TimePast.mono (state (H G)) (coord G (m := m)),fun _ hs i => TimePast.mem _ _ hs le_rfl i,?_,?_,?_⟩
  · intro s t hs ht
    rcases ht.eq_or_lt with rfl|h
    · refine ⟨_,?_,HistoryFree.free G m hs (show s < s+1 by linarith),?_⟩
      · rfl
      intro i
      rw [sub_self]
      exact zero_mem _
    refine ⟨_,?_,HistoryFree.free G m hs h,?_⟩
    · rfl
    intro i
    exact StarAlgebra.subset_adjoin ℂ {coord G t i - coord G s i} (Set.mem_singleton _)
  · intro s t hs ht i
    rcases ht.eq_or_lt with rfl|h
    · simp
    rw [scaled G m hs h,map_smul,WickChain.centered (DrivingField.standard G m h i),smul_zero]
  intro s t hs ht i
  rcases ht.eq_or_lt with rfl|h
  · simp
  rw [scaled G m hs h,star_smul,(DrivingField.symm G m s t i).star_eq,
    smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    WickChain.variance (DrivingField.standard G m h i) (state (H G)).normalized]
  simp [← sq]
  rw [← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h.le),Complex.ofReal_sub]

end
end Microstates.BrownianLaw
