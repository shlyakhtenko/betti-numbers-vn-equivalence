import Microstates.StageEstimates
import Microstates.StageTail

namespace Microstates.StageApprox
open StageModel StagePairs StageBase CommonStage SemidirectProduct Transvection
  StageIdentification CStarAbsorption Complementation CanonicalTrace StageDensity ThreeSteps StageTests
open scoped Classical ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
variable (n : ℕ)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 12000000

def j := (regular (common n)).comp (includeOld n)

theorem compare {U H : Type} [Group U] [Group H] {V : Type} [CStarAlgebra V]
    [PartialOrder V] [StarOrderedRing V] (τ : FaithfulTracialState V)
    (u : U →* unitary V) (v : H →* unitary V)
    {a b c : U} {x y z : H} (h : a = b*c) (e : y*z = x)
    (hc : u c = v z) {δ : ℝ} (hb : d τ (u b) (v y) < δ) : d τ (u a) (v x) < δ := by
  rw [h,← e,map_mul,map_mul,hc]
  apply lt_of_le_of_lt (StageTests.product _ _ _ _ _)
  simpa [d,gap] using hb

theorem approx {r : G n →* G (n+1)} {D : (G n →* G (n+1)) → Prop}
    (C : StageTail.Choice n r D) (δ : ℝ) (hd : 0 < δ) :
    ∃ (s : G n →* G (n+1)) (p : Iso (G (n+1)) (common n)), D s ∧
      (∀ k : A n, rep p (s (inr k)) = j n (inr k)) ∧
      ∀ i, d (state (common n)) (rep p (s (letter (subgroups n) i)))
        (j n (letter (subgroups n) i)) < δ := by
  obtain ⟨w,p,hp,hk,ho⟩ := StageEstimates.estimates n r C.base hd
  obtain ⟨s,hs,hb,hl,hw⟩ := C.change (fun i => WordAssembly.embed (w i))
  let v := regular (common n)
  have h (x) : rep p (NextAmalgam.left n x) = v (includeP n x) := Subtype.ext (hp x)
  refine ⟨s,p,hs,?_,?_⟩
  · intro k
    rw [hb,j,MonoidHom.comp_apply,CommonStage.base,← NextAmalgam.left_base n (StageInclusion.iota n k)]
    exact h _
  · rintro ⟨i,_|_⟩
    · change d _ (rep p (s (old n i))) (v (includeOld n (old n i))) < δ
      have he : FreshStage.noise n r i * includeP n (C.tail i) = includeOld n (old n i) := by
        have a : includeNext n (r (old n i)) = includeP n (C.tail i) := by
          rw [C.image]
          exact DFunLike.congr_fun (StageTail.same n) _
        rw [FreshStage.noise,a,inv_mul_cancel_right]
      have a : rep p (r (old n i)) = v (includeP n (C.tail i)) :=
        (congrArg (rep p) (C.image i)).trans (h _)
      exact compare _ _ _ (hw i) he a (ho i)
    · change d _ (rep p (s (kept n i))) _ < δ
      rw [hl]
      exact hk i

end
end Microstates.StageApprox
