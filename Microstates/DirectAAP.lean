import Microstates.JointAAP
import Microstates.LongWords

namespace Microstates.DirectAAP
open WordAAP JointAAP LocalWords WordCapture ThreeSteps Filter CStarAbsorption NielsenShear
  Complementation
open scoped Topology ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (N Q : StarSubalgebra ℂ A)
    (v : Joint G →* unitary A)
local notation "U" => (fun g => (restrict v g : A))
local notation "Y" => (fun j => (v (fresh j) : A))

theorem relative (hu : denseIn τ (restrict v) N) (hv : denseIn τ v Set.univ)
    (mem : ∀ g, U g ∈ N)
    (gen : Q.toSubalgebra = Algebra.adjoin ℂ (Set.range (fun k : K => U (SemidirectProduct.inr k))))
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (step : ∀ i (w : G) (c : G → GroupHilbert G), Good c →
      ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
        (∀ k : K, θ (U (SemidirectProduct.inr k)) = U (SemidirectProduct.inr k)) ∧
        (∀ j, i < j → θ (Y j) = Y j) ∧
        (∀ g, gap τ (θ (U g)) (U g) ≤ r i * ‖c g‖) ∧
        gap τ (θ (U w)) (Y i) ≤ r i * ‖c w - groupDelta 1‖) :
    RelativeTracialAAP τ N Q := by
  have each (ε : ℝ) (he : 0 < ε) :
      ∃ (w : Fin 3 → G) (φ : A ≃⋆ₐ[ℂ] A),
        (∀ x, τ.positiveMap (φ x) = τ.positiveMap x) ∧ Set.EqOn φ id Q ∧
        (∀ j, gap τ (φ (U (StageModel.letter family j))) (U (StageModel.letter family j)) ≤ ε) ∧
        ∀ j, gap τ (φ (U (w j))) (Y j) ≤ ε := by
    obtain ⟨w,θ,ht,hb,hx,hw,hy,hf⟩ := WordAssembly.select τ N Q (fun g => ⟨U g,mem g⟩)
      Y gen LongWords.single r hr step he
    obtain ⟨φ,t,b,m,e⟩ := telescope τ θ ht Q hb (fun j => U (StageModel.letter family j))
      (fun j => U (WordAssembly.embed (w j))) Y hx hw hy hf
    refine ⟨fun j => WordAssembly.embed (w j),φ,t,b,fun j => (m j).trans (by linarith),fun j => (e j).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
      (by positivity)).trans (by linarith)
  choose w θ ht hq hx hy using fun n : ℕ => each (1/((n : ℝ)+1)) (by positivity)
  refine criterion τ N Q v hu hv mem θ w ht hq ?_ ?_ ?_
  · intro n k
    apply hq n
    change U (SemidirectProduct.inr k) ∈ Q.toSubalgebra
    rw [gen]
    exact Algebra.subset_adjoin ⟨k,rfl⟩
  · exact fun j => squeeze_zero (fun _ => norm_nonneg _) (fun n => hx n j)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact fun j => squeeze_zero (fun _ => norm_nonneg _) (fun n => hy n j)
      tendsto_one_div_add_atTop_nhds_zero_nat

end
end Microstates.DirectAAP
