import Microstates.RawRotation
import Microstates.RotatedLimit

namespace Microstates.RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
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
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))


def turns (s : ℝ) (i : G × Fin m) : unitary (Alg (H G)) :=
  ⟨U c s i.1, CocyclePath.unit c _ _⟩

abbrev Match := Related (state (H G)) (AdaptedLimit.past G m) (coord G (m := m)) (turns c)

theorem trace {x y : Alg (H G)} (h : Match c x y) :
    (state (H G)).positiveMap y = (state (H G)).positiveMap x :=
  h.trace (BrownianLaw.law G m) (fun s _ i => CocyclePath.adapted c s i.1)

theorem coordinate {t : ℝ} (ht : 0 ≤ t) (i : G × Fin m) :
    Match c (coord G t i) (motion c t i) := by
  have hz : coord G 0 i = 0 := by rw [coord,BrownianNoise.zero,map_zero]
  rcases ht.eq_or_lt with rfl|ht
  · rw [hz,RotatedLimit.zero]
    exact JointRotation.base (zero_mem _)
  refine ⟨{t},by simpa using ht,fun g hg => ?_⟩
  have incl := hg t (Finset.mem_singleton_self t)
  have ex (n : ℕ) : ∃ b, (g n).time b = t := by
    obtain ⟨b,hb⟩ := incl n _ le_rfl
    exact ⟨b,hb.trans (MeshSample.partition ht n).last⟩
  choose b hb using ex
  refine ⟨fun n => RotatedGrid.sum c (g n).time i (b n),⟨?_,?_⟩,?_⟩
  · refine ⟨2 * Real.sqrt t,by positivity,fun n => ?_⟩
    simpa only [hb n,(g n).zero,sub_zero] using
      RotatedGrid.bound c _ (g n).strictTime (g n).zero.ge i (b n)
  · have h0 : Tendsto (fun n => J (RotationCauchy.approx (fun s => U c s i.1)
        (fun s => coord G s i) t n)) atTop (𝓝 (J (motion c t i))) := by
      simpa only [RotationCauchy.approx,RotationDistance.run,InverseRotation.step,
        InverseRotation.increment,star_star,sums,RotatedGrid.sum] using RotatedLimit.limit c ht i
    have q := CommonLimit.limit (state (H G)) (BrownianLaw.law G m)
      (V := fun s => U c s i.1) (fun s _ => CocyclePath.adapted c s i.1)
      (fun s => CocyclePath.unit c s i.1) ht i (CocyclePath.continuous c i.1)
      g b incl hb h0
    simpa only [RotationDistance.run,InverseRotation.step,InverseRotation.increment,
      star_star,RotatedGrid.sum] using q
  intro n
  have e := GridLaw.step (AdaptedLimit.past G m) (coord G (m := m))
    (g n).time (turns c ∘ (g n).time) i (b n)
  rw [hb n,(g n).zero,hz,sub_zero] at e
  exact e

theorem polynomial_equiv (t : ℝ) :
    ∃ e : TimePast.raw (coord G (m := m)) t ≃⋆ₐ[ℂ] TimePast.raw (motion c) t,
      ∀ x : TimePast.raw (coord G (m := m)) t, Match c x.val (e x).val ∧
        (state (H G)).positiveMap (e x).val = (state (H G)).positiveMap x.val := by
  exact RawRotation.trace_equiv (τ := state (H G)) (u := turns c) (R := motion c)
    (BrownianLaw.law G m) (fun s _ i => CocyclePath.adapted c s i.1)
    (fun _ ht i => coordinate c ht i) t

end
end Microstates.RotationMoments
