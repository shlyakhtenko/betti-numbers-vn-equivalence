import Microstates.MatrixTrace
import Microstates.Kernel

/-!
# Strong limits of matrices over the group von Neumann algebra

The columns at the identity determine the images of all translates. We also record
that matrix algebra membership and the unnormalized trace pass to strong limits.
-/

namespace Microstates.MatrixLimit

open Complementation Blocks MatrixTrace Filter
open scoped Topology

/-- The elementary vectors in the finite Hilbert direct sum. -/
def basisSet (F G : Type*) [DecidableEq F] : Set (PiLp 2 (fun _ : F ↦ GroupHilbert G)) :=
  {x | ∃ (j : F) (g : G), x = PiLp.single 2 j (groupDelta g)}

/-- The elementary vectors span a dense subspace, also for uncountable groups. -/
theorem dense_basis (F G : Type*) [Fintype F] [DecidableEq F] :
    Dense (Submodule.span ℂ (basisSet F G) : Set (PiLp 2 (fun _ : F ↦ GroupHilbert G))) := by
  let K := Submodule.span ℂ (basisSet F G)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply eq_top_iff.mpr
  intro x _
  rw [← sum_single x]
  apply K.topologicalClosure.sum_mem
  intro j _
  let J := ContinuousLinearMap.adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : F ↦ GroupHilbert G) j)
  have h : Submodule.span ℂ (Set.range (groupDelta (G := G))) ≤ K.comap J.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    change J (groupDelta g) ∈ K
    exact Submodule.subset_span ⟨j, g, adjoint_proj_apply j _⟩
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G)
  rw [← adjoint_proj_apply]
  exact hd.induction (P := fun y ↦ J y ∈ K.topologicalClosure)
    (fun _ hy ↦ K.le_topologicalClosure (h hy))
    (K.isClosed_topologicalClosure.preimage J.continuous) (x j)

variable {F G : Type*} [Fintype F] [Group G]
local notation "D" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "M" => (D →L[ℂ] D)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

/-- Right translation carries Cauchy convergence of the identity column to every
elementary vector. The product uniformity assembles all the rows at once. -/
theorem cauchy_basis [DecidableEq F] (T : ℕ → M) (hT : ∀ n, InAlgebra (T n))
    (h : ∀ i j, CauchySeq (fun n ↦ block (T n) i j (groupDelta (1 : G)))) :
    ∀ v ∈ basisSet F G, CauchySeq (fun n ↦ T n v) := by
  rintro _ ⟨j, g, rfl⟩
  let v : D := PiLp.single 2 j (groupDelta g)
  have hc : CauchySeq (fun n ↦ (T n v).ofLp) := by
    apply (cauchy_pi_iff' (fun _ : F ↦ GroupHilbert G)).mpr
    intro i
    rw [Filter.map_map]
    change CauchySeq (fun n ↦ T n (PiLp.single 2 j (groupDelta g)) i)
    have he (n : ℕ) : T n (PiLp.single 2 j (groupDelta g)) i =
        rightRegular g⁻¹ (block (T n) i j (groupDelta (1 : G))) := by
      rw [← block_apply]
      exact groupVonNeumann_apply_delta (hT n i j) g
    simp_rw [he]
    exact (rightRegular g⁻¹).isometry.uniformContinuous.comp_cauchySeq (h i j)
  exact (PiLp.uniformContinuous_toLp 2 (fun _ : F ↦ GroupHilbert G)).comp_cauchySeq hc

omit [Group G] in
/-- Strong convergence passes to each block. -/
theorem block_limit (T : ℕ → M) (A : M)
    (h : ∀ v, Tendsto (fun n ↦ T n v) atTop (𝓝 (A v))) (i j : F) (x : GroupHilbert G) :
    Tendsto (fun n ↦ block (T n) i j x) atTop (𝓝 (block A i j x)) := by
  classical
  simp only [block_apply]
  exact (PiLp.continuous_apply 2 (fun _ : F ↦ GroupHilbert G) i).continuousAt.tendsto.comp
    (h (PiLp.single 2 j x))

/-- Commutation with every member of the commutant passes to the strong limit. -/
theorem inAlgebra_limit (T : ℕ → M) (hT : ∀ n, InAlgebra (T n)) (A : M)
    (h : ∀ v, Tendsto (fun n ↦ T n v) atTop (𝓝 (A v))) : InAlgebra A := by
  intro i j
  change block A i j ∈ (groupVonNeumannAlgebra G : Set Op)
  rw [groupVonNeumannAlgebra_coe]
  intro B hB
  apply ContinuousLinearMap.ext
  intro x
  apply tendsto_nhds_unique_of_eventuallyEq
    (B.continuous.continuousAt.tendsto.comp (block_limit T A h i j x))
    (block_limit T A h i j (B x))
  refine Eventually.of_forall fun n ↦ ?_
  have hn : block (T n) i j ∈ (groupVonNeumannAlgebra G : Set Op) := hT n i j
  rw [groupVonNeumannAlgebra_coe] at hn
  exact DFunLike.congr_fun (hn B hB) x

/-- Convergence of just the diagonal entries at the identity suffices for the trace. -/
theorem tr_limit_of_diagonal (T : ℕ → M) (A : M)
    (h : ∀ i, Tendsto (fun n ↦ block (T n) i i (groupDelta (1 : G))) atTop
      (𝓝 (block A i i (groupDelta (1 : G))))) :
    Tendsto (fun n ↦ tr (T n)) atTop (𝓝 (tr A)) := by
  unfold tr groupVectorFunctional
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_const_nhds.inner (𝕜 := ℂ) (h i))

/-- Strong convergence implies convergence of the finite matrix trace. -/
theorem tr_limit (T : ℕ → M) (A : M)
    (h : ∀ v, Tendsto (fun n ↦ T n v) atTop (𝓝 (A v))) :
    Tendsto (fun n ↦ tr (T n)) atTop (𝓝 (tr A)) :=
  tr_limit_of_diagonal T A fun i ↦ block_limit T A h i i _

end Microstates.MatrixLimit
