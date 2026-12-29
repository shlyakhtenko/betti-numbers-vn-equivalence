import Microstates.NoiseHost

namespace Microstates.NoiseGenerators
open Monoid FreeConjugation CStarAbsorption CanonicalTrace Complementation StageIdentification
  NoiseHost BoundedClosure MomentClosure StageTests WordAAP ThreeSteps
open scoped ComplexOrder Classical
noncomputable section
set_option maxHeartbeats 1500000
variable (G : Type) [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
local notation "τ" => (state (H G))

theorem base_mem (g : G) : image G g ∈ pieces G none :=
  inc τ (part G none)
    (RegularBase.mem ((regular (H G)).comp (FreeNoise.letter (groups G) none)) g)

theorem circle_mem (i : ℕ) : (circle G i).val ∈ pieces G (some i) :=
  inc τ (part G (some i))
    (RegularBase.mem ((regular (H G)).comp (FreeNoise.letter (groups G) (some i)))
      (Multiplicative.ofAdd (1 : ℤ)))

theorem total (S : StarSubalgebra ℂ (Alg (H G)))
    (hg : ∀ g, image G g ∈ close τ S)
    (hu : ∀ i, (circle G i).val ∈ close τ S) : ∀ a, a ∈ close τ S := by
  let K := algebra τ S
  have power (i : ℕ) (n : ℕ) : ((circle G i)^n).val ∈ K := by
    change (circle G i).val ^ n ∈ K
    exact K.pow_mem (hu i) n
  have all (g : H G) : (regular (H G) g).val ∈ K := by
    induction g using CoprodI.induction_on with
    | one => rw [map_one]; exact K.one_mem
    | mul x y hx hy => rw [map_mul]; exact K.mul_mem hx hy
    | of i x =>
      cases i with
      | none => exact hg x
      | some i =>
        change Multiplicative ℤ at x
        change (regular (H G) (cyclic G i x)).val ∈ K
        have hx : x = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) := by
          apply Multiplicative.toAdd.injective
          simp
        rw [hx,map_zpow,map_zpow]
        rcases Int.eq_nat_or_neg (Multiplicative.toAdd x) with ⟨n,hn|hn⟩
        · rw [hn,zpow_natCast]; exact power i n
        rw [hn,zpow_neg,zpow_natCast]
        exact K.star_mem' (power i n)
  intro a ε he
  obtain ⟨c,hc⟩ := RegularBase.total (H G) a (Set.mem_univ _) _ (half_pos he)
  have hm : eval (regular (H G)) c ∈ K := by
    unfold eval Finsupp.sum
    exact K.sum_mem fun g _ => K.smul_mem (all g) _
  obtain ⟨x,hx,hg⟩ := hm _ (half_pos he)
  exact ⟨x,hx,(triangle _ _ _ _).trans_lt ((add_lt_add hg hc).trans_eq (add_halves ε))⟩

theorem family :
    ∃ s : ℕ → Alg (H G), (∀ n, IsSelfAdjoint (s n)) ∧
      (∀ n, WickChain.Standard (state (H G)).positiveMap.toLinearMap (s n)) ∧
      (∀ i, s i ∈ pieces G (some i)) ∧
      ∀ S : StarSubalgebra ℂ (Alg (H G)), (∀ g, image G g ∈ close τ S) →
        (∀ i, s i ∈ close τ S) → ∀ a, a ∈ close τ S := by
  have c := WickLimit.complete τ (traceGNSInclusion_surjective_of_normal
    (groupVonNeumannAlgebra (H G)) τ (CanonicalTrace.normal (H G)))
  choose s hs hw he using fun n => UniformCircle.convert_generator τ (circle G n) (haar G n) c
  exact ⟨s,hs,hw,fun i => (he i _).mpr (circle_mem G i),
    fun S hg h => total G S hg (fun i => (he i S).mp (h i))⟩

end
end Microstates.NoiseGenerators
