import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Topology.Bases

/-! Finite targets inside each level of an increasing dense union. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

/-- The first n points from each of the first n levels, including the endpoints. -/
def increasingTargets (N : ℕ → StarSubalgebra ℂ B) (a : ∀ n, ℕ → N n)
    (n : ℕ) : Set B :=
  Set.range (fun p : Fin (n + 1) × Fin (n + 1) => (a p.1 p.2 : B))

theorem increasingTargets_finite (N : ℕ → StarSubalgebra ℂ B) (a : ∀ n, ℕ → N n)
    (n : ℕ) : (increasingTargets N a n).Finite := Set.finite_range _

theorem increasingTargets_mono (N : ℕ → StarSubalgebra ℂ B) (a : ∀ n, ℕ → N n) :
    Monotone (increasingTargets N a) :=
  fun _ _ h _ ⟨p, hp⟩ =>
    ⟨(⟨p.1, lt_of_lt_of_le p.1.isLt (Nat.add_le_add_right h 1)⟩,
      ⟨p.2, lt_of_lt_of_le p.2.isLt (Nat.add_le_add_right h 1)⟩), hp⟩

theorem increasingTargets_subset (N : ℕ → StarSubalgebra ℂ B) (hN : Monotone N)
    (a : ∀ n, ℕ → N n) (n : ℕ) : increasingTargets N a n ⊆ N n :=
  fun _ ⟨p, hp⟩ => hp ▸ hN (Nat.le_of_lt_succ p.1.isLt) (a p.1 p.2).property

theorem increasingTargets_mem_union (N : ℕ → StarSubalgebra ℂ B)
    (a : ∀ n, ℕ → N n) (i j : ℕ) :
    (a i j : B) ∈ ⋃ n, increasingTargets N a n :=
  Set.mem_iUnion.mpr ⟨max i j,
    ⟨(⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩,
      ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩), rfl⟩⟩

theorem increasingTargets_dense (N : ℕ → StarSubalgebra ℂ B)
    (hunion : Dense (⋃ n, (N n : Set B)))
    (a : ∀ n, ℕ → N n) (ha : ∀ n, DenseRange (a n)) :
    Dense (⋃ n, increasingTargets N a n) :=
  fun x => (closure_minimal
    (show (⋃ n, (N n : Set B)) ⊆ closure (⋃ n, increasingTargets N a n) from
      fun z hz => match Set.mem_iUnion.mp hz with
      | ⟨i, hi⟩ => Metric.mem_closure_iff.mpr (fun _ hε =>
        match (ha i).exists_dist_lt ⟨z, hi⟩ hε with
        | ⟨j, hj⟩ => ⟨a i j, increasingTargets_mem_union N a i j, hj⟩))
    isClosed_closure) (hunion x)

/-- The source dense-union hypothesis supplies increasing finite targets at every level. -/
theorem increasingFiniteTargets_exists [TopologicalSpace.SeparableSpace B]
    (N : ℕ → StarSubalgebra ℂ B) (hN : Monotone N)
    (hunion : Dense (⋃ n, (N n : Set B))) :
    ∃ H : ℕ → Set B, (∀ n, (H n).Finite) ∧ Monotone H ∧
      (∀ n, H n ⊆ N n) ∧ Dense (⋃ n, H n) :=
  let a := fun n => TopologicalSpace.denseSeq (N n)
  ⟨increasingTargets N a, increasingTargets_finite N a,
    increasingTargets_mono N a, increasingTargets_subset N hN a,
    increasingTargets_dense N hunion a (fun n => TopologicalSpace.denseRange_denseSeq (N n))⟩

end CStarAbsorption
