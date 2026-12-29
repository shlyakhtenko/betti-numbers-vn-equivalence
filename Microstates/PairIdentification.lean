import Microstates.PairTest

namespace Microstates.PairIdentification
open CStarAbsorption FreeConjugation NormPair TraceGraph TraceSequence PairTest Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {D : ℕ → Option I → StarSubalgebra ℂ A}
    {u : ℕ → I → unitary A} {S : StarSubalgebra ℂ A} {f : S →⋆ₐ[ℂ] A}
    {x y : A} {a b : ℕ → A}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem identify (tr : ∀ z, τ.positiveMap (f z) = τ.positiveMap z.val)
    (law : ∀ n, ∀ {v w}, Paired (D n) (u n) v w → τ.positiveMap w = τ.positiveMap v)
    (p : ∀ n, Pair (D n) (u n) (a n) (b n))
    (ha : Tendsto (fun n => J (a n)) atTop (𝓝 (J x)))
    (hb : Tendsto (fun n => J (b n)) atTop (𝓝 (J y)))
    (hx : x ∈ S) (hd : ∀ ε : ℝ, 0 < ε → ∃ z, Test τ D u f z ∧ ‖J (z-x)‖ < ε) :
    Maps f x y := by
  let v : S := ⟨x,hx⟩
  have hv : Maps f x (f v) := ⟨v,rfl,rfl⟩
  refine ⟨v,rfl,traceHilbertInclusion_injective (faithfulTraceOfState τ) (dist_eq_zero.mp ?_)⟩
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨z,⟨w,hw,c,hc,pc⟩,hz⟩ := hd (ε/2) (half_pos he)
  have eq : dist (J y) (J w) = dist (J x) (J z) := by
    apply tendsto_nhds_unique_of_eventuallyEq (hb.dist hc.limit) (ha.dist
      (tendsto_const_nhds (x := J z)))
    filter_upwards [pc] with n hn
    exact NormPair.Pair.distance τ (p n) hn (law n)
  rw [map_sub,← dist_eq_norm,dist_comm] at hz
  refine (dist_triangle (J (f v)) (J w) (J y)).trans ?_
  rw [hv.distance hw tr,dist_comm (J w),eq]
  linarith

end
end Microstates.PairIdentification
