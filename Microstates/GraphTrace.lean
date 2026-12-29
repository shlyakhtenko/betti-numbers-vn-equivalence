import Microstates.CocycleGraph

namespace Microstates.GraphTrace
open CocycleGraph CyclicTrace CocycleDerivative CyclicCancellation FreeConjugation
  RealCocycle FreeComplements Complementation
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (u : G →* A) (s : A) {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) (fin : ∀ g, finite (c g))
    (V : Subalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ)
local notation "E" => TrivSqZeroExt A A
local notation "U" => jet u s hc fin
local notation "Z" => blocks (τ.comp value.toLinearMap) U (constants V)

omit [StarRing A] [StarModule ℂ A] in
theorem project {z : E} (hz : z ∈ Z) : value z ∈ blocks τ u V := by
  induction hz using Submonoid.closure_induction with
  | one => rw [map_one]; exact one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | mem a ha =>
    obtain ⟨g,x,ne,hx,tx,rfl⟩ := ha
    rw [map_mul]
    exact Submonoid.subset_closure ⟨g,value x,ne,(constant hx).1,tx,rfl⟩

variable (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ B)
    (ht : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ (u g) = 0)
    (hs : s ∈ B (some ())) (ts : τ s = 0) (hv : ∀ x ∈ V, x ∈ B (some ()))
include hf ht tr hm hg hs ts hv

theorem centered {z : E} (hz : z ∈ Z) : τ (slope z) = 0 := by
  have h : ∀ w ∈ Z, τ (slope z * value w) = 0 := by
    induction hz using Submonoid.closure_induction with
    | one =>
      intro w _
      change τ (0 * value w) = 0
      rw [zero_mul,map_zero]
    | mem a ha =>
      obtain ⟨g,x,ne,hx,tx,rfl⟩ := ha
      intro w hw
      rw [rule,(constant hx).2,mul_zero,zero_add,mul_assoc]
      exact cancel hf ht tr u hm hg hs ts fin ne (middle τ B u V hv hm hg
        (project u s hc fin V τ hw) (constant hx).1 tx)
    | mul a l ha hl ia il =>
      intro w hw
      rw [rule,add_mul,map_add,mul_assoc,mul_assoc,tr (value a),mul_assoc,
        ← map_mul,← map_mul,il _ ((Z).mul_mem hw ha),ia _ ((Z).mul_mem hl hw),add_zero]
  simpa using h 1 (Z).one_mem

theorem zero {z : E} (hz : z ∈ Algebra.adjoin ℂ (Set.range U ∪ (constants V : Set E))) :
    τ (slope z) = 0 := by
  have cyc (a b : E) : τ (slope (a*b)) = τ (slope (b*a)) := by
    rw [rule,rule,map_add,map_add,tr (value a),tr (slope a),add_comm]
  apply CoreTrace.generated U (constants V) (τ.comp slope) _ hz
  apply WordReduction.vanish U (constants V) (τ.comp value.toLinearMap) _ cyc _ _ ht
  · exact fun _ h => centered u s hc fin V τ B hf ht tr hm hg hs ts hv h
  · exact fun g => CoreTrace.group u τ B hf ht tr hm hg hs ts fin g
  · intro x
    rw [LinearMap.comp_apply,(constant x.property).2,map_zero]

end
end Microstates.GraphTrace
