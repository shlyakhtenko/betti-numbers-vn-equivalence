import Microstates.WordShear
import Microstates.WordSelection

namespace Microstates.WordAssembly
open LocalWords WordCapture CStarAbsorption WordSelection Complementation ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (N B : StarSubalgebra ℂ A)
    (u : G → N) (y : Fin 3 → A)
local notation "W" => GroupHilbert G
local notation "k0" => (fun k : K => (u (SemidirectProduct.inr k) : A))

theorem base (gen : B.toSubalgebra = Algebra.adjoin ℂ (Set.range k0))
    (θ : A ≃⋆ₐ[ℂ] A) (h : ∀ k, θ (k0 k) = k0 k) :
    Set.EqOn θ id B := by
  intro a ha
  change a ∈ B.toSubalgebra at ha
  rw [gen] at ha
  change θ a = a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨k,rfl⟩ := ha; exact h k
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one]
  | add a b _ _ ia ib => rw [map_add,ia,ib]
  | mul a b _ _ ia ib => rw [map_mul,ia,ib]

abbrev Letters := FreeGroup (StageModel.Labels family)

def embed (w : Letters) : G := SemidirectProduct.inl w

theorem strip {c : G → W} (hc : Good c) (g : G) : c (embed g.left) = c g := by
  have e := hc.cocycle (embed g.left) (SemidirectProduct.inr g.right)
  unfold embed at *
  rw [SemidirectProduct.inl_left_mul_inr_right,hc.base,map_zero,add_zero] at e
  exact e.symm

theorem select (gen : B.toSubalgebra = Algebra.adjoin ℂ (Set.range k0))
    (supply : ∀ ε : ℝ, 0 < ε → ∃ w c, Good c ∧ small c ε ∧ ‖c w - groupDelta 1‖ < ε)
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (step : ∀ i (w : G) (c : G → W), Good c →
      ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
        (∀ k, θ (k0 k) = k0 k) ∧ (∀ j, i < j → θ (y j) = y j) ∧
        (∀ g, gap τ (θ (u g)) (u g) ≤ r i * ‖c g‖) ∧
        gap τ (θ (u w)) (y i) ≤ r i * ‖c w - groupDelta 1‖)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → Letters) (θ : Fin 3 → A ≃⋆ₐ[ℂ] A),
      (∀ i a, τ.positiveMap (θ i a) = τ.positiveMap a) ∧ (∀ i, Set.EqOn (θ i) id B) ∧
      (∀ i j, gap τ (θ i (u (StageModel.letter family j))) (u (StageModel.letter family j)) ≤ ε/4) ∧
      (∀ i j, j < i → gap τ (θ i (u (embed (w j)))) (u (embed (w j))) ≤ ε/4) ∧
      (∀ i, gap τ (θ i (u (embed (w i)))) (y i) ≤ ε/4) ∧
      (∀ i j, i < j → θ i (y j) = y j) := by
  let R := 1 + ∑ i, r i
  have pos : 0 < R := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hr i)
  obtain ⟨w,c,hc,hx,hy,hw⟩ := three supply (ε/4/R) (by positivity)
  choose θ ht hk hf move target using fun i => step i (embed (w i).left) (c i) (hc i)
  have bound (i : Fin 3) {t : ℝ} (h : t < ε/4/R) : r i * t ≤ ε/4 := by
    apply (mul_le_mul_of_nonneg_left h.le (hr i)).trans
    have a : r i ≤ ∑ j, r j := Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ i)
    calc
      _ ≤ R * (ε/4/R) := mul_le_mul_of_nonneg_right (a.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
      _ = ε/4 := mul_div_cancel₀ _ pos.ne'
  refine ⟨fun j => (w j).left,θ,ht,fun i => base N B u gen _ (hk i),?_,?_,?_,hf⟩
  · exact fun i j => (move i _).trans (bound i (hx i j))
  · exact fun i j h => (move i _).trans (bound i (by rw [strip (hc i)]; exact hw i j h))
  · exact fun i => (target i).trans (bound i (by rw [strip (hc i)]; exact hy i))

theorem assemble (gen : B.toSubalgebra = Algebra.adjoin ℂ (Set.range k0))
    (near : RelativeTracialIsomorphismApprox τ N B)
    (supply : ∀ ε : ℝ, 0 < ε → ∃ w c, Good c ∧ small c ε ∧ ‖c w - groupDelta 1‖ < ε)
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (step : ∀ i (w : G) (c : G → W), Good c →
      ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
        (∀ k, θ (k0 k) = k0 k) ∧ (∀ j, i < j → θ (y j) = y j) ∧
        (∀ g, gap τ (θ (u g)) (u g) ≤ r i * ‖c g‖) ∧
        gap τ (θ (u w)) (y i) ≤ r i * ‖c w - groupDelta 1‖)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Fin 3 → Letters) (φ : N ≃⋆ₐ[ℂ] A), (∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val) ∧
      (∀ a : N, a.val ∈ B → φ a = a.val) ∧
      (∀ j, gap τ (φ (u (StageModel.letter family j))) (u (StageModel.letter family j)) < ε) ∧
      ∀ j, gap τ (φ (u (embed (w j)))) (y j) < ε := by
  obtain ⟨w,θ,ht,hb,hx,hw,hy,hf⟩ := select τ N B u y gen supply r hr step he
  exact ⟨w,WordApproximation.simultaneous τ N B near θ ht hb
    (fun j => u (StageModel.letter family j)) (fun j => u (embed (w j))) y he hx hw hy hf⟩

end
end Microstates.WordAssembly
