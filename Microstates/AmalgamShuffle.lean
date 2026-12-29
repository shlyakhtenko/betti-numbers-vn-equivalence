import Microstates.ImageBasis
import Microstates.TwoBases

namespace Microstates.AmalgamShuffle
open CStarAbsorption FreeBasis ImageBasis CornerWord ThreeSteps Filter
open scoped ComplexOrder Classical
noncomputable section
variable {A B C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (l : C →⋆ₐ[ℂ] A) (r : FreeGroup ℕ →* unitary A) (J : A →⋆ₐ[ℂ] B)
    (P : StarSubalgebra ℂ B) (s : FreeGroup ℕ →* unitary B)

def factors (i : Bool) := if i then P else J.range

def centered (i : Bool) : Set B :=
  {x | x ∈ factors J P i ∧ ∀ b ∈ (J.comp l).range, σ.positiveMap (b*x) = 0}

def groups (i : Bool) := if i then s else push r J

set_option maxHeartbeats 1800000 in
theorem pointwise (ha : Function.Surjective (traceGNSInclusion τ))
    (hb : Function.Surjective (traceGNSInclusion σ))
    (ht : ∀ x, σ.positiveMap (J x) = τ.positiveMap x)
    (h : Presents τ l r) (k : Relative σ (J.comp l) s P)
    (hm : Free σ (centered σ l J P))
    (gen : ∀ S : StarSubalgebra ℂ B, J.range ≤ S → P ≤ S →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap σ y a < ε) :
    ∃ θ : ℕ → A ≃⋆ₐ[ℂ] B, (∀ n x, σ.positiveMap (θ n x) = τ.positiveMap x) ∧
      (∀ n c, θ n (l c) = J (l c)) ∧
      ∀ x ε, 0 < ε → ∀ᶠ n in atTop, gap σ (θ n x) (J x) < ε := by
  have both (i : Bool) : Relative σ (J.comp l) (groups r J s i) (factors J P i) := by
    cases i
    · exact image τ σ l r J ht h
    · exact k
  have joint : Presents σ (J.comp l) (TwoBases.merged (groups r J s)) := by
    apply TwoBases.assemble σ (J.comp l) (groups r J s) (factors J P)
      (fun i => (both i).old) (fun i => (both i).fresh)
      (fun i => (both i).trace) (fun i => (both i).free) hm
    intro S hl hs a ε he
    have inc (i : Bool) : factors J P i ≤ BoundedClosure.algebra σ S :=
      (both i).dense S hl (hs i)
    obtain ⟨b,hb',gb⟩ := gen _ (inc false) (inc true) a _ (half_pos he)
    obtain ⟨y,hy,gy⟩ := hb' _ (half_pos he)
    exact ⟨y,hy,(WordAAP.triangle _ _ _ _).trans_lt ((add_lt_add gy gb).trans_eq (add_halves ε))⟩
  exact BasisShuffle.pointwise τ σ l r _ J ha hb ht h joint
    (fun g => (TwoBases.first (groups r J s) g).symm)

end
end Microstates.AmalgamShuffle
