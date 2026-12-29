import Microstates.RegularExtension
import Microstates.GraphClosure

namespace Microstates.RegularSpan
open CStarAbsorption GraphClosure BoundedClosure
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [Group G] [CStarAlgebra A] (v : G →* unitary A)
local notation "U" => Set.range (fun g => Subtype.val (v g))
local notation "S" => StarAlgebra.adjoin ℂ U

theorem span {x : A} (h : x ∈ S) : x ∈ Submodule.span ℂ U := by
  induction h using StarAlgebra.adjoin_induction with
  | mem _ hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,by dsimp only; rw [map_one]; rfl⟩)
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b
  | star _ hx a =>
    clear hx
    induction a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact Submodule.subset_span ⟨g⁻¹,by dsimp only; rw [map_inv]; rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [star_add]; exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [star_smul]; exact Submodule.smul_mem _ _ a
  | mul _ _ hx hy a b =>
    clear hx hy
    induction a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      induction b using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        exact Submodule.subset_span ⟨g*j,by dsimp only; rw [map_mul]; rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
      | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c a

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
local notation "N" => BoundedClosure.algebra τ S
local notation "μ" => closedStageState τ N
local notation "J" => traceHilbertInclusion (faithfulTraceOfState μ)

def lift : G →* unitary N where
  toFun g := ⟨⟨(v g).val,inc τ S (StarAlgebra.subset_adjoin ℂ U ⟨g,rfl⟩)⟩,
    Subtype.ext (v g).property.1,Subtype.ext (v g).property.2⟩
  map_one' := Subtype.ext (Subtype.ext (congrArg (fun z : unitary A => z.val) (map_one v)))
  map_mul' g h := Subtype.ext (Subtype.ext (congrArg (fun z : unitary A => z.val) (map_mul v g h)))

set_option maxHeartbeats 1200000 in
theorem total :
    (Submodule.span ℂ (Set.range fun g => J (lift v τ g).val)).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range fun g => J (lift v τ g).val)).topologicalClosure
  have cl : IsClosed (M : Set (TraceHilbert (faithfulTraceOfState μ))) := isClosed_closure
  have aux : ∀ x ∈ Submodule.span ℂ U, ∃ b : N, b.val = x ∧ J b ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      exact ⟨(lift v τ g).val,rfl,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,rfl⟩)⟩
    | zero => exact ⟨0,rfl,by rw [map_zero]; exact M.zero_mem⟩
    | add _ _ _ _ a b =>
      obtain ⟨y,rfl,hy⟩ := a
      obtain ⟨z,rfl,hz⟩ := b
      exact ⟨y+z,rfl,by rw [map_add]; exact M.add_mem hy hz⟩
    | smul c _ _ a =>
      obtain ⟨y,rfl,hy⟩ := a
      exact ⟨c • y,rfl,by rw [map_smul]; exact M.smul_mem c hy⟩
  apply top_unique
  intro z _
  refine closure_minimal ?_ cl (traceHilbertInclusion_dense (faithfulTraceOfState μ) z)
  rintro _ ⟨a,rfl⟩
  rw [← cl.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨x,hx,hd⟩ := (show a.val ∈ MomentClosure.close τ S from a.property) ε he
  obtain ⟨b,rfl,hb⟩ := aux x (span v hx)
  refine ⟨J b,hb,?_⟩
  rw [dist_comm,← GraphClosure.distance,dist_eq_norm,← map_sub]
  exact hd

end
end Microstates.RegularSpan
