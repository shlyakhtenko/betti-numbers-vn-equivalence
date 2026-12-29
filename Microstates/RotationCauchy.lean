import Microstates.MeshSample
import Microstates.DyadicTrace
import Microstates.IncrementLaw

namespace Microstates.RotationCauchy
open CStarAbsorption Filter TraceDistance TraceProjection InverseRotation MeshSample
open scoped ComplexOrder Topology InnerProductSpace
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => τ.positiveMap.toLinearMap

theorem sq (x : A) : square L x = ‖J x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  rfl

theorem faithful : TraceProjection.FaithfulTrace L := by
  refine ⟨τ.normalized,τ.tracial,fun x => map_star τ.positiveMap x,
    fun x => (sq τ x).symm ▸ sq_nonneg _,?_⟩
  intro x hx
  rw [sq,sq_eq_zero_iff,norm_eq_zero] at hx
  exact traceHilbertInclusion_injective (faithfulTraceOfState τ) (hx.trans (map_zero _).symm)

variable {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A} {V : ℝ → A} {t : ℝ}
    (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S) (hv : Adapted W V) (hu : ∀ s, V s ∈ unitary A)

def approx (V X : ℝ → A) (t : ℝ) (n : ℕ) :=
  RotationDistance.run V X (DyadicMesh.mesh t n) (2^n)

include hs hv hu in
theorem estimate (ht : 0 < t) (i : I) {n m : ℕ} (h : n ≤ m) {r : ℝ}
    (he : ∀ s ∈ Set.Icc 0 t, dist (J (V s)) (J (V (left t n s))) ≤ r) :
    dist (J (approx V (fun s => S s i) t m)) (J (approx V (fun s => S s i) t n)) ^ 2
      ≤ t * (2 * r^2) := by
  classical
  rw [dist_eq_norm,← map_sub,← sq,approx,approx,← refine_grid ht h]
  have ha : Adapted W (V ∘ left t n) := fun s h0 =>
    hs.mono (spec ht n h0).2.1 (hv _ (spec ht n h0).1)
  have f := faithful τ
  apply RotationDistance.compare i f (IncrementLaw.increments f hs) hv ha hu
    (fun s => hu _) (partition ht m)
  intro k hk
  rw [sq,map_sub,← dist_eq_norm]
  exact pow_le_pow_left₀ dist_nonneg (he _ ⟨(partition ht m).nonneg k,
    (partition ht m).le_end hk.le⟩) 2

include hs hv hu in
theorem cauchy (ht : 0 < t) (i : I) (hc : ContinuousOn (fun s => J (V s)) (Set.Ici 0)) :
    CauchySeq (fun n => J (approx V (fun s => S s i) t n)) := by
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hc.mono (Set.Icc_subset_Ici_self : Set.Icc (0:ℝ) t ⊆ Set.Ici 0))
  rw [Metric.cauchySeq_iff']
  intro ε hε
  let r := Real.sqrt (ε^2 / (4*t))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp uc r hr
  obtain ⟨n,hn⟩ := ((tendsto_const_nhds (x := t)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))).eventually
      (gt_mem_nhds hδ) |>.exists
  refine ⟨n,fun m hm => ?_⟩
  have small (s : ℝ) (h : s ∈ Set.Icc 0 t) : dist (J (V s)) (J (V (left t n s))) ≤ r := by
    obtain ⟨hl,le,lt⟩ := spec ht n h.1
    refine le_of_lt (hd s h (left t n s) ⟨hl,le.trans h.2⟩ ?_)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    exact (sub_lt_iff_lt_add'.mpr lt).trans hn
  have hh := estimate τ hs hv hu ht i hm small
  have er : t * (2*r^2) = ε^2/2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  rw [er] at hh
  nlinarith

end
end Microstates.RotationCauchy
