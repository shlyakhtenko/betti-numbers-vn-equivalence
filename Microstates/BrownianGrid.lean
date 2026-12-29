import Microstates.TimeRestriction
import Microstates.BrownianNoise

namespace Microstates.BrownianGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

theorem disjoint {I : Type} [Countable I] (j : I → Fin m) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i < b i) (hd : ∀ i k, i ≠ k → j i ≠ j k ∨ b i ≤ a k ∨ b k ≤ a i) :
    Free (state (H G)).positiveMap.toLinearMap
      (TimeRestriction.sides (pieces G none) (fun i => BrownianNoise.increment G (j i) (a i) (b i))) := by
  obtain ⟨f,v,inj,ort,e⟩ := TimeRestriction.extend j a b ha h hd
  exact TimeRestriction.restrict (y := fun i => BrownianNoise.field G (v i)) f inj
    (fun i => congrArg (BrownianNoise.field G) (e i))
    (FieldJet.free (state (H G)) (independent G) (mem G) (standard G) (symmetric G) v ort)

theorem grid (m : ℕ) {n : ℕ} (T : Fin (n+1) → ℝ) (ht : StrictMono T) (hz : 0 ≤ T 0) :
    Free (state (H G)).positiveMap.toLinearMap
      (TimeRestriction.sides (pieces G none) (fun i : Fin n × Fin m =>
        BrownianNoise.increment G i.2 (T i.1.castSucc) (T i.1.succ))) := by
  apply disjoint
  · intro i
    exact hz.trans (ht.monotone (Fin.zero_le _))
  · intro i
    exact ht Fin.castSucc_lt_succ
  intro i k ne
  by_cases e : i.2 = k.2
  · have hn : i.1 ≠ k.1 := fun he => ne (Prod.ext he e)
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact Or.inr (Or.inl (ht.monotone hl))
    exact Or.inr (Or.inr (ht.monotone hl))
  exact Or.inl e

end
end Microstates.BrownianGrid
