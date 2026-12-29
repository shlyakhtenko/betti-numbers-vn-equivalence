import Microstates.TimePast
import Microstates.RotationCauchy

namespace Microstates.ReverseIntegral
open CStarAbsorption Filter InverseRotation TraceDistance
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A} {S R : ℝ → I → A}
    {V : ℝ → A} {t : ℝ}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem inverse (law : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (rot : IncrementLaw.Law τ.positiveMap.toLinearMap W R)
    (hv : Adapted W V) (hu : ∀ s ≥ 0, V s ∈ unitary A)
    (i : I) (hS : S 0 i = 0) (hR : R 0 i = 0) (ht : 0 < t)
    (h : Tendsto (fun n => J (RotationCauchy.approx V (fun s => S s i) t n))
      atTop (𝓝 (J (R t i)))) :
    Tendsto (fun n => J (step V (fun s => R s i) (DyadicMesh.mesh t n) (2^n)))
      atTop (𝓝 (J (S t i))) := by
  classical
  have f := RotationCauchy.faithful τ
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have e := square_error_eq f law.mono hv
    (X := fun s => R s i) (Y := fun s => S s i)
    (fun s hs => rot.adapted s hs i) (fun s hs => law.adapted s hs i)
    ((IncrementLaw.increments f rot).centered i) ((IncrementLaw.increments f law).centered i)
    hu (MeshSample.partition ht n)
  simp only [hS,hR,sub_zero,RotationCauchy.sq,map_sub,← dist_eq_norm] at e
  dsimp only
  rw [dist_comm,dist_comm _ (J (S t i))]
  exact ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp e).symm

theorem included (S R : ℝ → I → A) (t : ℝ)
    (hm : ∀ s ≥ 0, s ≤ t → ∀ i, S s i ∈ TimePast.W τ R s) :
    TimePast.W τ S t ≤ TimePast.W τ R t := by
  have he : TimePast.raw S t ≤ TimePast.W τ R t := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨s,hs,hst,i,rfl⟩
    exact TimePast.mono τ R hst (hm s hs hst i)
  intro x hx
  apply WickJoint.twice τ (TimePast.raw R t)
  intro ε hε
  obtain ⟨a,ha,hg⟩ := hx ε hε
  exact ⟨a,he ha,hg⟩

theorem recover (law : IncrementLaw.Law τ.positiveMap.toLinearMap (TimePast.W τ S) S)
    (rot : IncrementLaw.Law τ.positiveMap.toLinearMap (TimePast.W τ S) R)
    (V : ℝ → I → A) (had : ∀ s ≥ 0, ∀ i, V s i ∈ TimePast.W τ S s) (hu : ∀ s ≥ 0, ∀ i, V s i ∈ unitary A)
    (hS : ∀ i, S 0 i = 0) (hR : ∀ i, R 0 i = 0)
    (lim : ∀ s > 0, ∀ i, Tendsto
      (fun n => J (RotationCauchy.approx (fun r => V r i) (fun r => S r i) s n))
      atTop (𝓝 (J (R s i))))
    (hv : ∀ s ≥ 0, s ≤ t → ∀ i, V s i ∈ TimePast.W τ R s) :
    TimePast.W τ S t = TimePast.W τ R t := by
  have sub (s : ℝ) := included τ R S s (fun r hr _ => rot.adapted r hr)
  apply le_antisymm _ (sub t)
  apply included
  intro s hs hst i
  rcases hs.eq_or_lt with rfl|hs
  · rw [hS]; exact zero_mem _
  let v := fun r => V r i
  have ha (r : ℝ) (hr : 0 ≤ r) (he : r ≤ s) : v r ∈ TimePast.W τ R r :=
    hv r hr (he.trans hst) i
  have d := inverse τ law rot (V := v) (fun r hr => had r hr i) (fun r hr => hu r hr i)
    i (hS i) (hR i) hs (lim s hs i)
  apply WickJoint.twice τ (TimePast.raw R s)
  apply (BoundedClosure.mem τ (TimePast.W τ R s)).mpr
  apply isClosed_closure.mem_of_tendsto d
  filter_upwards with n
  refine subset_closure ⟨_,step_mem (TimePast.mono τ R) (MeshSample.partition hs n)
    (V := v) (X := fun r => R r i) ha (fun r hr _ => TimePast.mem τ R hr le_rfl i),rfl⟩

end
end Microstates.ReverseIntegral
