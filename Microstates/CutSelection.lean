import Microstates.CutLoss
import Microstates.FullSupport

/-! Combining the single-vector estimates, separation and averaging. -/
namespace Microstates.CutSelection
open Complementation MatrixTrace Rectangular Displacement Selection Admissible WordBound
open scoped Pointwise

variable {G F I : Type*} [Group G] [Fintype F] [Fintype I]
variable (J : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : I => GroupHilbert G))

theorem countable {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) : Countable G := by
  let T := (S : Set G) ∪ (S : Set G)⁻¹
  have ht : T.Finite := S.finite_toSet.union S.finite_toSet.inv
  letI : Countable T := ht.countable.to_subtype
  let f (l : List T) := (l.map Subtype.val).prod
  apply Function.Surjective.countable (f := f)
  intro g
  obtain ⟨w, hw, he, _⟩ := shortest_word hS g
  refine ⟨w.attach.map (fun x => (⟨x.val, hw x.val x.property⟩ : T)), ?_⟩
  unfold f
  rw [List.map_map]
  change (w.attach.map Subtype.val).prod = g
  simpa using he

theorem kernel_mem (hj : Equivariant J) : InAlgebra J.ker.starProjection := by
  have h := (RangeTrace.projections_mem hj).1
  rw [Submodule.starProjection_orthogonal'] at h
  simpa only [sub_sub_cancel] using InAlgebra.one.sub h

variable (hj : Equivariant J) (hr : Kernel.RealEntries J.ker.starProjection)
  (Y : Finset G) (hs : ∀ i j g, g ∉ Y → entry J i j (groupDelta (1 : G)) g = 0)

include hj hr hs in
theorem estimates [Countable G] :
    Estimates J.ker.starProjection Y (tr (1 - J.ker.starProjection)) := by
  intro ψ hψ
  have hpos (g : G) : 0 ≤ ψ g := by
    obtain ⟨_,_,_,_,_,_,he⟩ := hψ
    rw [he]
    exact sq_nonneg _
  obtain ⟨Ω,m,a,_,ha⟩ := CutAction.exists_cuts hψ
  have hp : IsStarProjection J.ker.starProjection := isStarProjection_starProjection
  exact ⟨CutDensity.X a hp, CutDensity.admissible a hp (kernel_mem J hj) hr, a.q,
    fun g _ => (ha g).2, CutLoss.bound a J hj Y hs, CutDensity.linear a hp hpos (fun g => (ha g).1)⟩

include hj hr hs in
/-- Proposition 2.3 in squared-displacement form, for every real kernel with
a finitely supported equivariant defining operator. -/
theorem universal {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {K : ℝ} (hk : 0 < K) :
    ∃ A ∈ matrices J.ker.starProjection, Support.projection A = J.ker.starProjection ∧
      Universal A S K ∧ tr (J.ker.starProjection - A) ≤
        2 * constant S Y (tr (1 - J.ker.starProjection)) ^ 2 / K := by
  letI := countable hS
  have hp : IsStarProjection J.ker.starProjection := isStarProjection_starProjection
  exact FullSupport.from_estimates _ hp (kernel_mem J hj) hr hS (tr_nonneg hp.one_sub.nonneg)
    (estimates J hj hr Y hs) hk

end Microstates.CutSelection
