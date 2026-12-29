import Microstates.CommonRefinement
import Microstates.RotationCauchy

namespace Microstates.CommonLimit
open CommonRefinement RotationCauchy
open CStarAbsorption Filter TraceDistance TraceProjection InverseRotation MeshSample
open scoped ComplexOrder Topology InnerProductSpace
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

variable {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A} {V : ℝ → A} {t : ℝ}
    (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S) (hv : Adapted W V) (hu : ∀ s, V s ∈ unitary A)


include hs hv hu in
theorem estimate_grid (ht : 0 < t) (i : I) (g : Grid) (n b : ℕ)
    (h : ∀ k ≤ 2^n, DyadicMesh.mesh t n k ∈ Set.range g.time)
    (hb : g.time b = t) {r : ℝ}
    (he : ∀ s ∈ Set.Icc 0 t, dist (J (V s)) (J (V (left t n s))) ≤ r) :
    dist (J (RotationDistance.run V (fun s => S s i) g.time b))
      (J (approx V (fun s => S s i) t n)) ^ 2 ≤ t * (2 * r^2) := by
  classical
  obtain ⟨l,p,eq⟩ := represent (A := A) ht n g h
  have el : b = l := g.strictTime.injective (hb.trans p.last.symm)
  subst b
  rw [dist_eq_norm,← map_sub,← RotationCauchy.sq,approx,← eq]
  have ha : Adapted W (V ∘ left t n) := fun s h0 =>
    hs.mono (spec ht n h0).2.1 (hv _ (spec ht n h0).1)
  have f := faithful τ
  apply RotationDistance.compare i f (IncrementLaw.increments f hs) hv ha hu
    (fun s => hu _) p
  intro k hk
  rw [RotationCauchy.sq,map_sub,← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (he _ ⟨p.nonneg k,p.le_end hk.le⟩) 2

include hs hv hu in
theorem limit (ht : 0 < t) (i : I) (hc : ContinuousOn (fun s => J (V s)) (Set.Ici 0))
    (g : ℕ → Grid) (b : ℕ → ℕ)
    (h : ∀ n k, k ≤ 2^n → DyadicMesh.mesh t n k ∈ Set.range (g n).time)
    (hb : ∀ n, (g n).time (b n) = t)
    {x : A} (hx : Tendsto (fun n => J (approx V (fun s => S s i) t n)) atTop (𝓝 (J x))) :
    Tendsto (fun n => J (RotationDistance.run V (fun s => S s i) (g n).time (b n)))
      atTop (𝓝 (J x)) := by
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  let ε := e/2
  have hε : 0 < ε := half_pos he
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hc.mono (Set.Icc_subset_Ici_self : Set.Icc (0:ℝ) t ⊆ Set.Ici 0))
  let r := Real.sqrt (ε^2 / (4*t))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp uc r hr
  have smallmesh : Tendsto (fun n : ℕ => t / (2:ℝ)^n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := t)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  filter_upwards [smallmesh.eventually (gt_mem_nhds hδ),Metric.tendsto_nhds.mp hx ε hε] with n hn hx'
  have small (s : ℝ) (h : s ∈ Set.Icc 0 t) : dist (J (V s)) (J (V (left t n s))) ≤ r := by
    obtain ⟨hl,le,lt⟩ := spec ht n h.1
    refine le_of_lt (hd s h (left t n s) ⟨hl,le.trans h.2⟩ ?_)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    exact (sub_lt_iff_lt_add'.mpr lt).trans hn
  have hh := estimate_grid τ hs hv hu ht i (g n) n (b n) (h n) (hb n) small
  have er : t * (2*r^2) = ε^2/2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  rw [er] at hh
  refine lt_of_le_of_lt (dist_triangle _ (J (approx V (fun s => S s i) t n)) _) ?_
  change dist _ (J (approx V (fun s => S s i) t n)) + dist _ _ < e
  refine (add_lt_add ?_ hx').trans_eq (add_halves e)
  change _ < ε
  nlinarith

end
end Microstates.CommonLimit
