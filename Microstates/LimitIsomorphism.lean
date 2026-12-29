import Microstates.TracialLimit
import Microstates.RegularExtension

namespace Microstates.LimitIsomorphism
open CStarAbsorption Complementation Filter TraceUnitary TestSchedule
open scoped Topology ComplexOrder Classical
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

variable (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]
variable (π : ∀ i, G i →* unitary V.toStarSubalgebra)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => TraceHilbert (faithfulTraceOfState τ)

set_option maxHeartbeats 3000000 in
theorem from_tests
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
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
    ∃ θ : V.toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVonNeumannAlgebra (DirectLimit G ρ)).toStarSubalgebra,
      ∀ a, groupVectorFunctional (θ a).val = τ.positiveMap a := by
  letI := complete V τ hnormal
  obtain ⟨Φ,htrace,hspan⟩ := TracialLimit.representation τ ρ π trace F gen E start retain bound b hb approx
  obtain ⟨θ,ht,_⟩ := RegularExtension.extend τ Φ (traceGNSInclusion_surjective_of_normal V τ hnormal)
    (fun g => by by_cases h : g = 1 <;> simpa only [h,if_true,if_false] using htrace g) hspan
  exact ⟨θ,ht⟩

end
end Microstates.LimitIsomorphism
