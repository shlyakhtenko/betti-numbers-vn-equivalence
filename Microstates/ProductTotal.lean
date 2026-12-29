import Microstates.ProductCopy
import Microstates.AmalgamTotal

namespace Microstates.ProductTotal
open CStarAbsorption WordAAP AmalgamTotal ProductCopy
open scoped ComplexOrder
noncomputable section
variable {D F K A : Type} [Group D] [Group F] [Group K]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
  (v : D × F →* unitary A) (u : K →* unitary A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => TraceHilbert (faithfulTraceOfState τ)

theorem total (hc : ∀ d : D, ∀ x : K, Commute (v (d,1)) (u x))
    (hd : denseIn τ v Set.univ)
    (hb : denseIn τ u (Set.range fun g : F => (v (1,g)).val)) :
    (Submodule.span ℂ (Set.range fun x => J (product v u hc x).val)).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range fun x => J (product v u hc x).val)).topologicalClosure
  have cl : IsClosed (M : Set L) := isClosed_closure
  have mem (d : D) (x : K) : J ((v (d,1)).val * (u x).val) ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(d,x),rfl⟩)
  have basis (x : D × F) : J (v x).val ∈ M := by
    obtain ⟨d,g⟩ := x
    have h := push τ u M cl (v (d,1)) 1 (v (1,g)).val (hb _ ⟨g,rfl⟩) (fun k => by
      change J ((v (d,1)).val * (u k).val * 1) ∈ M
      rw [mul_one]
      exact mem d k)
    rw [show (d,g) = (d,1)*(1,g) by simp,map_mul]
    change J ((v (d,1)).val * (v (1,g)).val * 1) ∈ M at h
    rw [mul_one] at h
    exact h
  apply top_unique
  intro z _
  refine closure_minimal ?_ cl (traceHilbertInclusion_dense (faithfulTraceOfState τ) z)
  rintro _ ⟨a,rfl⟩
  have h := push τ v M cl 1 1 a (hd a (Set.mem_univ _)) (fun x => by
    change J (1 * (v x).val * 1) ∈ M
    simpa using basis x)
  change J (1 * a * 1) ∈ M at h
  simpa using h

end
end Microstates.ProductTotal
