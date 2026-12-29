import Microstates.HistoryGrid
import Microstates.AdaptedLimit

namespace Microstates.HistoryFree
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

theorem disjoint {K : Type} [Countable K] (l r : K → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, l i < r i)
    (hd : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    ∃ D : Option ((G × Fin m) × K) → StarSubalgebra ℂ (Alg (H G)),
      Free (state (H G)).positiveMap.toLinearMap D ∧
      ∀ i k, coord G (r k) i - coord G (l k) i ∈ D (some (i,k)) := by
  let x (p : Fin m × K) := BrownianNoise.increment G p.1 (l p.2) (r p.2)
  have hf : Free (state (H G)).positiveMap.toLinearMap (sides (pieces G none) x) := by
    unfold x
    apply BrownianGrid.disjoint
    · exact fun i => hl i.2
    · exact fun i => hr i.2
    intro i j ne
    by_cases e : i.1 = j.1
    · exact Or.inr (hd _ _ (fun h => ne (Prod.ext e h)))
    exact Or.inl e
  let D := sides ⊥ (BrownianOrbit.orbit G x)
  let f := (Equiv.prodAssoc G (Fin m) K)
  refine ⟨fun i => D (i.map f),?_,?_⟩
  · have inj : Function.Injective (Option.map f) := by
      intro i j
      cases i <;> cases j <;> simp [f.injective.eq_iff]
    intro i z hz
    apply BrownianOrbit.free G x hf (i := i.map f)
    induction hz with
    | single hx tx => exact .single hx tx
    | cons hx tx ne _ ih => exact .cons hx tx (fun e => ne (inj e)) ih
  intro i k
  rw [coord,coord,← map_sub,BrownianNoise.scaled G i.2 (hl k) (hr k),
    BrownianOrbit.formula,mul_smul_comm,smul_mul_assoc,← BrownianOrbit.formula,← Complex.coe_smul]
  exact (D (some (i.1,i.2,k))).smul_mem
    (StarAlgebra.subset_adjoin ℂ {BrownianOrbit.orbit G x (i.1,i.2,k)} (Set.mem_singleton _)) _

theorem rawFree (ha : 0 ≤ a) (hb : a < b) :
    Free (state (H G)).positiveMap.toLinearMap (sides (raw (coord G (m := m)) a)
      (fun i : G × Fin m => coord G b i - coord G a i)) := by
  have hz (i : G × Fin m) : coord G 0 i = 0 := by simp [coord,BrownianNoise.zero]
  intro k z h
  obtain ⟨u,hu,hw⟩ := FinitePast.finite _ _ _ hz h
  obtain ⟨D,hf,hm⟩ := disjoint G m (start u a) (stop u b)
    (fun i => by cases i with
      | none => exact ha
      | some i => exact PastEndpoints.lower u i)
    (fun i => by cases i with
      | none => exact hb
      | some i => exact PastEndpoints.lt u hu i)
    (separated hu)
  exact grouped (state (H G)) _ hz D hf hm hw

theorem free (ha : 0 ≤ a) (hb : a < b) :
    Free (state (H G)).positiveMap.toLinearMap (sides (past G m a)
      (fun i : G × Fin m => coord G b i - coord G a i)) := by
  apply HistoryGrid.sub _ (WickJoint.freeClosure _ _ (rawFree G m ha hb))
  intro i
  cases i with
  | none => exact le_rfl
  | some i => exact fun _ h => BoundedClosure.inc _ _ h

end
end Microstates.HistoryFree
