import Microstates.MildLimit

namespace Microstates.MildEndpoint
open CStarAbsorption MildLimit MildDamping MildOrthogonal FreeConjugation
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem estimate (D : Option I → StarSubalgebra ℂ A)
    (hf : Free τ.positiveMap.toLinearMap D) (B : ℕ → Set (Option I))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (X : ℕ → A) (hx : ∀ i, X i ∈ BlockPast.block τ D (B i))
    (hz : ∀ i, τ.positiveMap (X i) = 0) (hs : ∀ i, X i ∈ skewAdjoint A)
    (n : ℕ) {t r b : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (hv : ∀ i, τ.positiveMap (X i * X i) = -2*((t/2^n*r:ℝ):ℂ))
    (hb : ∀ i, ‖X i‖ ≤ b) :
    ‖J (partialU X (2^n) - decay (t*r) • (1:A) -
      MildSum.integral X (weights t r n) (2^n))‖ ≤ MildBound.error τ (2^n) (t/2^n*r) b := by
  letI : Nontrivial A := ⟨1,0,fun h => by
    have e := τ.normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  have h := MildBound.estimate τ D hf B hd X hx hz hs (2^n)
    (by positivity : 0 ≤ t/2^n*r) hv hb (weights t r n) (recurrence _ _ _)
    (MildLimit.bounded ht hr n)
  rw [show weights t r n (2^n) = 1 by simp [weights,last,decay],one_smul,
    show weights t r n 0 = decay (t*r) by simp [weights]] at h
  exact h

end
end Microstates.MildEndpoint
