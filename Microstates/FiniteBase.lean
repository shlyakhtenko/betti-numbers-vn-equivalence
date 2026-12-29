import Microstates.RingDensity
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Microstates.FiniteBase
open WordAAP StageTests CanonicalTrace CStarAbsorption Complementation RingDensity
open scoped ComplexOrder
noncomputable section
variable {A G : Type*} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (u : G →* unitary A) (Q : StarSubalgebra ℂ A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem generated [Finite G] (hd : denseIn τ u Q) (hm : ∀ g, (u g).val ∈ Q) :
    Q.toSubalgebra = Algebra.adjoin ℂ (Set.range (fun g => (u g).val)) := by
  let F := Set.range (fun g => (u g).val)
  let V := Submodule.span ℂ F
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  apply le_antisymm
  · intro x hx
    have h : J x ∈ closure (↑(V.map J) : Set _) := by
      apply Metric.mem_closure_iff.mpr
      intro ε he
      obtain ⟨c,hc⟩ := hd x hx ε he
      refine ⟨J (eval u c),⟨eval u c,?_,rfl⟩,?_⟩
      · unfold eval Finsupp.sum
        exact V.sum_mem (fun g _ => V.smul_mem _ (Submodule.subset_span ⟨g,rfl⟩))
      · rw [dist_comm,dist_eq_norm,← map_sub]
        exact hc
    rw [(V.map J).closed_of_finiteDimensional.closure_eq] at h
    obtain ⟨y,hy,e⟩ := h
    have ex := traceHilbertInclusion_injective (faithfulTraceOfState τ) e
    rw [← ex]
    exact (show V ≤ (Algebra.adjoin ℂ F).toSubmodule from
      Submodule.span_le.mpr (fun _ ha => Algebra.subset_adjoin ha)) hy
  · apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    exact hm g

end
end Microstates.FiniteBase
