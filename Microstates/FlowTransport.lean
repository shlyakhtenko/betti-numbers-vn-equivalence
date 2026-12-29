import Microstates.FlowGraph
import Microstates.WickGeneration
import Microstates.CanonicalTrace

namespace Microstates.FlowTransport
open FlowModel Complementation CanonicalTrace
open CStarAbsorption FreeConjugation WickChain
open scoped ComplexOrder Classical
noncomputable section
variable {G A B : Type} [Group G]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : FaithfulTracialState A} {σ : FaithfulTracialState B}
  {u : G →* A} {v : G →* B} {S : ℕ → A} {T : ℕ → B}
variable {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => traceHilbertInclusion (faithfulTraceOfState σ)

def Statement (τ : FaithfulTracialState A) (u : G →* A) (S : ℕ → A) (F : Finset G) :=
  ∃ d : G → A, (∀ g, HasSum (fun h => ∑ j, c j g h • (u h * S j.val * u h⁻¹)) (d g)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∃ f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] A,
        Function.Injective f ∧ (∀ a, τ.positiveMap (f a) = groupVectorFunctional a.val) ∧
        ∀ g ∈ F, ‖traceHilbertInclusion (faithfulTraceOfState τ)
          (f (regular G g).val - u g - (Complex.I • (Real.sqrt t • d g)) * u g)‖ ≤ C * t

theorem transport (M : Model τ u S) (N : Model σ v T) {F : Finset G}
    (h : Statement c τ u S F) : Statement c σ v T F := by
  obtain ⟨e,tr,hu,hs⟩ := FlowGraph.identify M N
  let p : A →⋆ₐ[ℂ] B := e
  have hp : ∀ a, σ.positiveMap (p a) = τ.positiveMap a := tr
  obtain ⟨d,hd,C,hC,h⟩ := h
  refine ⟨fun g => e (d g),fun g => ?_,C,hC,fun t ht => ?_⟩
  · have z := (hd g).map p.toLinearMap.toAddMonoidHom (WickGeneration.cont p)
    change HasSum (fun h => e (∑ j, c j g h • (u h * S j.val * u h⁻¹))) (e (d g)) at z
    simpa only [map_sum,map_smul,map_mul,hu,hs] using z
  obtain ⟨f,inj,tf,hf⟩ := h t ht
  refine ⟨p.comp f,e.injective.comp inj,fun a => (tr _).trans (tf a),fun g hg => ?_⟩
  have z := (traceHilbertInclusion_norm_of_traceHom τ σ p hp
    (f (regular G g).val - u g - (Complex.I • (Real.sqrt t • d g)) * u g)).trans_le (hf g hg)
  have eq (x : A) : p x = e x := rfl
  simp only [eq,← Complex.coe_smul,map_sub,map_mul,map_smul,hu] at z
  rw [← Complex.coe_smul,map_sub,map_sub]
  exact z

end
end Microstates.FlowTransport
