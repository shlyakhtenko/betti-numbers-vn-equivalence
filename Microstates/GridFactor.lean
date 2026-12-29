import Microstates.ProductGrid

namespace Microstates.GridFactor
open ProductGrid NormedSpace SplitRefinement
open DrivingField DriverPath BlockPast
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

variable (m : ℕ) (T : ℕ → ℝ)

def slice (i : ℕ) : Set (Option (G × ℕ × Fin m)) :=
  {k | ∃ p, k = some p ∧ p.2.1 = i}

omit [Group G] in
theorem separateSlice : Pairwise (fun i j => Disjoint (slice G m i) (slice G m j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl,hp⟩ ⟨q,eq,hq⟩
  cases eq
  exact ne (hp.symm.trans hq)

variable {m} (w : Space (G × Fin m))


theorem inside (ht : StrictMono T) (hz : 0 ≤ T 0) (i : ℕ) :
    delta G T w i ∈ block (state (H G)) (family G m T) (slice G m i) := by
  have ha := hz.trans (ht.monotone (Nat.zero_le i))
  have hb := ht (Nat.lt_succ_self i)
  let B := block (state (H G)) (family G m T) (slice G m i)
  rw [delta,diff G w ha hb,DriverPath.step,← Complex.coe_smul]
  apply B.smul_mem
  apply B.smul_mem
  apply BlockPast.limit
  apply isClosed_closure.mem_of_tendsto (DrivingField.sum G ha hb w)
  filter_upwards with s
  apply subset_closure
  apply B.sum_mem
  intro p _
  rw [← Complex.coe_smul]
  apply B.smul_mem
  let q := (p.1,i,p.2)
  apply BlockPast.inside (state (H G)) (family G m T) (s := slice G m i) (i := some q) ⟨q,rfl,rfl⟩
  exact StarAlgebra.subset_adjoin ℂ {X G m (T i) (T (i+1)) p} (Set.mem_singleton _)

theorem factor (ht : StrictMono T) (hz : 0 ≤ T 0) (i : ℕ) :
    (state (H G)).positiveMap (exp (delta G T w i) *
      product (fun j => exp (delta G T w j)) i) =
    (state (H G)).positiveMap (exp (delta G T w i)) *
      (state (H G)).positiveMap (product (fun j => exp (delta G T w j)) i) := by
  have e : Disjoint (slice G m i) {k | ∃ j < i, k ∈ slice G m j} := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨j,hj,hk'⟩
    exact Set.disjoint_left.mp (separateSlice G m (ne_of_gt hj)) hk hk'
  have f (j) := BlockPast.exponential _ _ (inside G T w ht hz j)
  exact BlockPast.factor _ _ (ProductGrid.free G m T ht hz) e (f i)
    (BlockProduct.before _ _ _ (slice G m) i (fun j _ => f j))

end
end Microstates.GridFactor
