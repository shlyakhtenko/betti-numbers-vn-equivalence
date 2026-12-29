import Microstates.TraceUnitary
import Microstates.RingLimit

/-! Application of the metric argument to a finite von Neumann algebra. -/
namespace Microstates.TracialLimit
open CStarAbsorption Filter TraceUnitary TestSchedule
open scoped Topology ComplexOrder Classical
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : FaithfulTracialState A) [CompleteSpace (U τ)]
variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]
variable (π : ∀ i, G i →* unitary A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => TraceHilbert (faithfulTraceOfState τ)

set_option maxHeartbeats 600000 in
theorem representation
    (trace : ∀ i (g : G i), τ.positiveMap (π i g).val = if g = 1 then 1 else 0)
    (F : ∀ i, Set (G i)) (gen : ∀ i, Subgroup.closure (F i) = ⊤)
    (E : ∀ i, FiniteTests (G i →₀ ℂ))
    (start : ∀ i, ∀ g ∈ F i, Finsupp.single g 1 ∈ (E i).val)
    (retain : ∀ n x, x ∈ (E n).val → RingLimit.push ρ n x ∈ (E (n+1)).val)
    (bound : ∀ n x, x ∈ (E n).val →
      dist (J (StageTests.eval (π n) x))
        (J (StageTests.eval (π (n+1)) (RingLimit.push ρ n x))) ≤ radius n)
    (b : ℕ → L) (hb : DenseRange b)
    (approx : ∀ n j, j ≤ n → ∃ x ∈ (E n).val, dist (b j) (J (StageTests.eval (π n) x)) ≤ radius n) :
    ∃ Φ : DirectLimit G ρ →* unitary A,
      (∀ g, τ.positiveMap (Φ g).val = if g = 1 then 1 else 0) ∧
      (Submodule.span ℂ (Set.range (fun g => J (Φ g).val))).topologicalClosure = ⊤ := by
  let P : ∀ i, G i →* U τ := fun i => (forget τ).symm.toMonoidHom.comp (π i)
  have e (n) (x : G n →₀ ℂ) :
      RingLimit.eval P (embed τ) n x = J (StageTests.eval (π n) x) := by
    simp only [RingLimit.eval,StageTests.eval,Finsupp.sum,map_sum,map_smul]
    rfl
  obtain ⟨Φ,hΦ,hspan⟩ := RingLimit.representation ρ P (embed τ) (isometry τ) F gen E
    start retain (fun n x hx => by simp only [e]; exact bound n x hx) b
    (fun n j hj => by simp only [e]; exact approx n j hj)
  refine ⟨(forget τ).toMonoidHom.comp Φ,?_,?_⟩
  · exact Intertwining.limit_trace ρ P _ (observable τ) trace Φ hΦ
  · exact top_unique fun x _ => hspan (hb x)

end
end Microstates.TracialLimit
