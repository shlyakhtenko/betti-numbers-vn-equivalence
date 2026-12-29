import Microstates.RotatedGrid
import Microstates.RotationCauchy

namespace Microstates.RotatedLimit
open CocyclePath RotatedGrid
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem exists_limit (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (u : ℕ → V.toStarSubalgebra) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, ‖u n‖ ≤ R)
    (hc : CauchySeq (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (u n))) :
    ∃ v : V.toStarSubalgebra, ‖v‖ ≤ R ∧
      Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (u n)) atTop
        (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) v)) := by
  obtain ⟨x,hx,_,e⟩ := bounded_traceHilbert_cauchy_exists_limit V τ hnormal u R hR hb hc
  exact ⟨x,hx,e⟩
end
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))


def sums (t : ℝ) (i : G × Fin m) (n : ℕ) := RotatedGrid.sum c (mesh t n) i (2^n)

variable {t : ℝ}

theorem cauchy (ht : 0 < t) (i : G × Fin m) : CauchySeq (fun n => J (sums c t i n)) := by
  have h := RotationCauchy.cauchy (state (H G)) (BrownianLaw.law G m)
    (V := fun s => U c s i.1) (fun s _ => CocyclePath.adapted c s i.1)
    (fun s => CocyclePath.unit c s i.1) ht i (CocyclePath.continuous c i.1)
  simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
    InverseRotation.increment,star_star,sums,RotatedGrid.sum] using h

theorem convergence (ht : 0 < t) (i : G × Fin m) :
    ∃ x : Alg (H G), ‖x‖ ≤ 2 * Real.sqrt t ∧
      Tendsto (fun n => J (sums c t i n)) atTop (𝓝 (J x)) := by
  have hb (n : ℕ) : ‖sums c t i n‖ ≤ 2 * Real.sqrt t := by
    have p := MeshSample.partition ht n
    simpa only [sums,p.last,p.zero,sub_zero] using
      RotatedGrid.bound c _ (strict ht n) p.zero.ge i (2^n)
  exact exists_limit
    (groupVonNeumannAlgebra (H G)) (state (H G)) (CanonicalTrace.normal (H G))
    (sums c t i) (2 * Real.sqrt t) (by positivity) hb (cauchy c ht i)

def motion (t : ℝ) (i : G × Fin m) : Alg (H G) :=
  if h : 0 < t then (convergence c h i).choose else 0

theorem zero (i : G × Fin m) : motion c 0 i = 0 := dif_neg (lt_irrefl _)

theorem bound (t : ℝ) (i : G × Fin m) : ‖motion c t i‖ ≤ 2 * Real.sqrt t := by
  unfold motion
  split
  · exact (convergence c ‹0 < t› i).choose_spec.1
  rw [norm_zero]
  positivity

theorem limit (ht : 0 < t) (i : G × Fin m) :
    Tendsto (fun n => J (sums c t i n)) atTop (𝓝 (J (motion c t i))) := by
  have e : motion c t i = (convergence c ht i).choose := dif_pos ht
  simp only [e]
  exact (convergence c ht i).choose_spec.2

theorem adapted (t : ℝ) (i : G × Fin m) : motion c t i ∈ AdaptedLimit.past G m t := by
  by_cases h : 0 < t
  · apply WickJoint.twice (state (H G)) (TimePast.raw (DriverPath.coord G (m := m)) t)
    apply (BoundedClosure.mem (state (H G)) (AdaptedLimit.past G m t)).mpr
    apply isClosed_closure.mem_of_tendsto (limit c h i)
    filter_upwards with n
    refine subset_closure ⟨sums c t i n,?_,rfl⟩
    apply (AdaptedLimit.past G m t).sum_mem
    intro k hk
    have p := MeshSample.partition h n
    have hl := Finset.mem_range.mp hk
    have hu : U c (mesh t n k) i.1 ∈ AdaptedLimit.past G m t := (BrownianLaw.law G m).mono (p.le_end hl.le)
      (CocyclePath.adapted c (mesh t n k) i.1)
    let B := AdaptedLimit.past G m t
    have hS (j : ℕ) (hj : j ≤ 2^n) : coord G (mesh t n j) i ∈ B :=
      TimePast.mem _ _ (p.nonneg j) (p.le_end hj) i
    exact B.mul_mem (B.mul_mem (B.star_mem' hu) (sub_mem (hS _ hl) (hS _ hl.le))) hu
  rw [motion,dif_neg h]
  exact zero_mem _

end
end Microstates.RotatedLimit
