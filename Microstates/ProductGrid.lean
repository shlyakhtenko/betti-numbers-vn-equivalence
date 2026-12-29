import Microstates.DriverPath
import Microstates.BlockProduct

namespace Microstates.ProductGrid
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

def letters (p : ℕ × Fin m) :=
  BrownianNoise.increment G p.2 (T p.1) (T (p.1+1))

def family := TimeRestriction.sides ⊥ (BrownianOrbit.orbit G (letters G m T))

theorem free (ht : StrictMono T) (hz : 0 ≤ T 0) :
    Free (state (H G)).positiveMap.toLinearMap (family G m T) := by
  apply BrownianOrbit.free
  unfold letters
  apply BrownianGrid.disjoint
  · exact fun i => hz.trans (ht.monotone (Nat.zero_le i.1))
  · exact fun i => ht (Nat.lt_succ_self _)
  intro i j ne
  by_cases e : i.2 = j.2
  · have h : i.1 ≠ j.1 := fun he => ne (Prod.ext he e)
    rcases lt_or_gt_of_ne h with h|h
    · exact Or.inr (Or.inl (ht.monotone h))
    exact Or.inr (Or.inr (ht.monotone h))
  exact Or.inl e

def colors (i : ℕ) : Set (Option (G × ℕ × Fin m)) :=
  {k | ∃ p, k = some p ∧ p.2.1 / 2 = i}

omit [Group G] in
theorem separate : Pairwise (fun i j => Disjoint (colors G m i) (colors G m j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl,hp⟩ ⟨q,eq,hq⟩
  cases eq
  exact ne (hp.symm.trans hq)

variable {m} (w : Space (G × Fin m))

def delta (i : ℕ) := Complex.I • (path G w (T (i+1)) - path G w (T i))

theorem inside (ht : StrictMono T) (hz : 0 ≤ T 0) (i : ℕ) :
    delta G T w i ∈ block (state (H G)) (family G m T) (colors G m (i/2)) := by
  have ha := hz.trans (ht.monotone (Nat.zero_le i))
  have hb := ht (Nat.lt_succ_self i)
  let B := block (state (H G)) (family G m T) (colors G m (i/2))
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
  apply BlockPast.inside (state (H G)) (family G m T) (s := colors G m (i/2)) (i := some q) ⟨q,rfl,rfl⟩
  exact StarAlgebra.subset_adjoin ℂ {X G m (T i) (T (i+1)) p} (Set.mem_singleton _)

theorem skew (ht : StrictMono T) (hz : 0 ≤ T 0) (i : ℕ) : delta G T w i ∈ skewAdjoint (Alg (H G)) := by
  have ha := hz.trans (ht.monotone (Nat.zero_le i))
  have hb := ht (Nat.lt_succ_self i)
  rw [delta,diff G w ha hb,DriverPath.step,skewAdjoint.mem_iff,star_smul,star_smul,
    (DrivingField.self G ha hb w).star_eq]
  simp

open SplitRefinement BlockProduct

theorem estimate [Nontrivial (Alg (H G))] (ht : StrictMono T) (hz : 0 ≤ T 0)
    (n : ℕ) (r : ℝ) (hr : ∀ i < n, ‖delta G T w (2*i+1)‖ * ‖delta G T w (2*i)‖ ≤ r) :
    ‖(state (H G)).positiveMap
      (product (fine (fun i => delta G T w (2*i+1)) (fun i => delta G T w (2*i))) n *
        star (product (coarse (fun i => delta G T w (2*i+1)) (fun i => delta G T w (2*i))) n)) - 1‖ ≤
      n * (‖tr (state (H G))‖ * (2*r)^2 * ‖tr (state (H G))‖) := by
  refine BlockProduct.estimate (state (H G)) (family G m T) (free G m T ht hz)
    (colors G m) (separate G m) (fun i => delta G T w (2*i+1)) (fun i => delta G T w (2*i))
    n ?_ ?_ (fun _ => skew G T w ht hz _) (fun _ => skew G T w ht hz _) r hr
  · intro i _
    have h := inside G T w ht hz (2*i+1)
    rwa [show (2*i+1)/2=i by omega] at h
  intro i _
  have h := inside G T w ht hz (2*i)
  rwa [show (2*i)/2=i by omega] at h

end
end Microstates.ProductGrid
