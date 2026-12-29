import Microstates.LimitIsomorphism
import Microstates.StageChain

namespace Microstates.RecursiveLimit
open CStarAbsorption Complementation Filter TestSchedule StageChain
open scoped Topology ComplexOrder Classical
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

variable (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable {P R : ℕ → Type*}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => TraceHilbert (faithfulTraceOfState τ)

set_option maxHeartbeats 3000000 in
theorem choose
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (fg : ∀ i, Group.FG (G i))
    (π : ∀ n, P n → G n →* unitary V.toStarSubalgebra)
    (r : ∀ n, R n → G n →* G (n+1))
    (init : P 0) (b : ℕ → L) (hb : DenseRange b)
    (trace : ∀ i p (g : G i), τ.positiveMap (π i p g).val = if g = 1 then 1 else 0)
    (dense : ∀ n p, DenseRange (fun x => J (StageTests.eval (π n p) x)))
    (step : ∀ n p (E : FiniteTests (G n →₀ ℂ)), ∃ (s : R n) (q : P (n+1)),
      ∀ x ∈ E.val, dist (J (StageTests.eval (π n p) x))
        (J (StageTests.eval (π (n+1) q) (Finsupp.mapDomain (r n s) x))) ≤ radius n) :
    ∃ s : ∀ n, R n, ∃ θ : V.toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVonNeumannAlgebra (DirectLimit G (maps (fun n => r n (s n))))).toStarSubalgebra,
      ∀ a, groupVectorFunctional (θ a).val = τ.positiveMap a := by
  choose F gen fin using fun i => Group.fg_iff.mp (fg i)
  let test (i : ℕ) : FiniteTests (G i →₀ ℂ) :=
    ⟨(fun g => Finsupp.single g (1 : ℂ)) '' F i, (fin i).image _⟩
  obtain ⟨p,s,E,_,h⟩ := choose_tests (fun n a x => J (StageTests.eval (π n a) x))
    (fun n a => Finsupp.mapDomain (r n a)) (fun _ _ _ _ => True)
    test b init dense (fun n a D => by
      obtain ⟨w,q,hw⟩ := step n a D
      exact ⟨w,q,trivial,hw⟩)
  refine ⟨s,LimitIsomorphism.from_tests V τ (maps (fun n => r n (s n))) (fun n => π n (p n))
    hnormal (fun i => trace i (p i)) F gen E ?_ ?_ ?_ b hb (fun i => (h i).2.2.1)⟩
  · exact fun i g hg => (h i).2.1 ⟨g,hg,rfl⟩
  · intro n x hx
    rw [RingLimit.push,successor]
    exact (h n).2.2.2.1 x hx
  · intro n x hx
    rw [RingLimit.push,successor]
    exact (h n).2.2.2.2 x hx

end
end Microstates.RecursiveLimit
