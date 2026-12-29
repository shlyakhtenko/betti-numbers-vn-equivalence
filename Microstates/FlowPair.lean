import Microstates.FlowModel

namespace Microstates.FlowPair
open FlowModel
open CStarAbsorption FreeConjugation WickChain
open scoped ComplexOrder Classical
noncomputable section
variable {G A B : Type} [Group G]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : FaithfulTracialState A} {σ : FaithfulTracialState B}
  {u : G →* A} {v : G →* B} {S : ℕ → A} {T : ℕ → B}

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
theorem wick_map (π : A →⋆ₐ[ℂ] B) (x : A) (k : ℕ) : π (wick x k) = wick (π x) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [wick]
  | one => rfl
  | more k ih ig => rw [wick,map_sub,map_mul,ih,ig]; rfl

variable (M : Model τ u S) (N : Model σ v T)
include M N

theorem group {x : A × B} (hx : x ∈ paired u v S T none) :
    σ.positiveMap x.2 = τ.positiveMap x.1 := by
  let w := u.prod v
  have adj (g : G) : star (w g) = w g⁻¹ := Prod.ext (M.adj g) (N.adj g)
  have unit (g : G) : w g ∈ unitary (A × B) :=
    ⟨by rw [adj,← map_mul,inv_mul_cancel,map_one],by rw [adj,← map_mul,mul_inv_cancel,map_one]⟩
  let p : G →* unitary (A × B) := {
    toFun g := ⟨w g,unit g⟩
    map_one' := Subtype.ext (map_one w)
    map_mul' g h := Subtype.ext (map_mul w g h) }
  have k : x ∈ Submodule.span ℂ (Set.range w) := RegularSpan.span p hx
  clear hx
  induction k using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; exact (N.trace g).trans (M.trace g).symm
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul c _ _ a => simp [a]

theorem noise (n : ℕ) {x : A × B} (hx : x ∈ paired u v S T (some n)) :
    σ.positiveMap x.2 = τ.positiveMap x.1 := by
  let y := (S n,T n)
  have sa : star y = y := Prod.ext (M.symmetric n) (N.symmetric n)
  have k := WickSpan.span sa hx
  clear hx
  unfold WickSpan.space at k
  induction k using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    change σ.positiveMap (StarAlgHom.snd ℂ A B (wick y j)) =
      τ.positiveMap (StarAlgHom.fst ℂ A B (wick y j))
    rw [wick_map,wick_map]
    cases j with
    | zero => exact σ.normalized.trans τ.normalized.symm
    | succ j => exact (N.standard n j).trans (M.standard n j).symm
  | zero => simp
  | add _ _ _ _ a b => simp [a,b]
  | smul c _ _ a => simp [a]

end
end Microstates.FlowPair
