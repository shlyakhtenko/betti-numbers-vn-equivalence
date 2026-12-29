import Microstates.StageDensity
import Microstates.StageFinite
import Microstates.NielsenShear
import CStarAbsorption.TracialAAPTransport

namespace Microstates.WordAAP
open CStarAbsorption StageTests StageDensity ThreeSteps Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A G H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Group G] [Group H] (τ : FaithfulTracialState A) (N Q : StarSubalgebra ℂ A)
    (u : G →* unitary A) (v : H →* unitary A)
    (θ : ℕ → A ≃⋆ₐ[ℂ] A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def denseIn (s : Set A) : Prop :=
  ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → ∃ c, gap τ (eval u c) x < ε

theorem triangle (a b c : A) : gap τ a c ≤ gap τ a b + gap τ b c := by
  unfold gap
  rw [← sub_add_sub_cancel a b c,map_add]
  exact norm_add_le _ _

theorem pointwise (ht : ∀ n x, τ.positiveMap (θ n x) = τ.positiveMap x)
    (hu : denseIn τ u N) (h : good τ (fun n => transport (θ n) u) u = ⊤)
    (x : A) (hx : x ∈ N) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n in atTop, gap τ (θ n x) x < η := by
  obtain ⟨c,hc⟩ := hu x hx (η/3) (by positivity)
  have ev := (tendsto_iff_norm_sub_tendsto_zero.mp
    (algebra τ (fun n => transport (θ n) u) u h c)).eventually
      (gt_mem_nhds (show 0 < η/3 by positivity))
  filter_upwards [ev] with n hn
  change ‖J (eval (transport (θ n) u) c) - J (eval u c)‖ < η/3 at hn
  rw [← map_sub,evaluate] at hn
  have hm : gap τ (θ n (eval u c)) (eval u c) < η/3 := hn
  have eq : gap τ x (eval u c) = gap τ (eval u c) x := by
    unfold gap
    rw [← neg_sub,map_neg,norm_neg]
  apply (ThreeSteps.step τ (θ n) (ht n) x (eval u c) x).trans_lt
  rw [eq]
  linarith [triangle τ (θ n (eval u c)) (eval u c) x]

theorem relative (ht : ∀ n x, τ.positiveMap (θ n x) = τ.positiveMap x)
    (hq : ∀ n, Set.EqOn (θ n) id Q)
    (hu : denseIn τ u N) (hv : denseIn τ v Set.univ)
    (h : good τ (fun n => transport (θ n) u) u = ⊤)
    (p : ℕ → H →* unitary A) (hp : ∀ n g, (p n g).val ∈ N)
    (k : good τ (fun n => transport (θ n) (p n)) v = ⊤) :
    RelativeTracialAAP τ N Q := by
  intro F hF hN z η ε hη hε
  obtain ⟨c,hc⟩ := hv z (Set.mem_univ _) _ (half_pos hε)
  have ev := (tendsto_iff_norm_sub_tendsto_zero.mp
    (algebra τ (fun n => transport (θ n) (p n)) v k c)).eventually (gt_mem_nhds (half_pos hε))
  have onF : ∀ᶠ n in atTop, ∀ x ∈ F, gap τ (θ n x) x < η :=
    (eventually_all_finite hF).mpr fun x hx => pointwise τ N u θ ht hu h x (hN hx) hη
  obtain ⟨n,hn,hf⟩ := (ev.and onF).exists
  refine ⟨θ n,ht n,hq n,hf,eval (p n) c,?_,?_⟩
  · unfold eval Finsupp.sum
    exact sum_mem fun g _ => N.smul_mem (hp n g) _
  change ‖J (eval (transport (θ n) (p n)) c) - J (eval v c)‖ < ε/2 at hn
  rw [← map_sub,evaluate] at hn
  exact (triangle τ _ (eval v c) z).trans_lt ((add_lt_add hn hc).trans_eq (add_halves ε))

end
end Microstates.WordAAP
