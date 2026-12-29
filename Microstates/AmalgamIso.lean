import Microstates.AmalgamTrace
import Microstates.AmalgamTotal
import Microstates.AmalgamMove
import Microstates.RegularExtension
import Microstates.StepTransfer

namespace Microstates.AmalgamIso
open CStarAbsorption Complementation StageIdentification CanonicalTrace AmalgamColor
  AmalgamForm WordAAP StageDensity
open scoped Classical ComplexOrder
noncomputable section
variable {B G H : Type} [Group B] [Fintype B] [Group G] [Group H]
  {F K : Bool → Type} [∀ i, Group (F i)] [∀ i, Group (K i)]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 5000000

theorem identify (w : H →* unitary (Alg G))
    (trace : ∀ x, x ≠ 1 → (state G).positiveMap (w x).val = 0)
    (span : (Submodule.span ℂ (Set.range fun x =>
      traceHilbertInclusion (faithfulTraceOfState (state G)) (w x).val)).topologicalClosure = ⊤) :
    ∃ p : Iso H G, ∀ x, p.e (regular H x).val = (w x).val := by
  have onto := traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra G)
    (state G) (CanonicalTrace.normal G)
  have ht (x) : (state G).positiveMap (w x).val = if x = 1 then 1 else 0 := by
    by_cases hx : x = 1
    · rw [hx,if_pos rfl,map_one]
      exact (state G).normalized
    · rw [if_neg hx]
      exact trace x hx
  obtain ⟨θ,hθ,hg⟩ := RegularExtension.extend (state G) w onto ht span
  refine ⟨⟨θ.symm,?_⟩,?_⟩
  · intro a
    have he := hθ (θ.symm a)
    rw [StarAlgEquiv.apply_symm_apply] at he
    exact he.symm
  · intro x
    have e : θ (w x).val = (regular H x).val := Subtype.ext (hg x)
    change θ.symm (regular H x).val = _
    rw [← e,StarAlgEquiv.symm_apply_apply]

theorem realize [∀ i, Countable (F i)]
    (f : ∀ i, B →* F i) (j : ∀ i, F i →* G)
    (k : ∀ i, B →* K i) (l : ∀ i, K i →* H)
    (hf : ∀ i, Function.Injective (f i)) (hj : ∀ i, Function.Injective (j i))
    (ag : ∀ d, j false (f false d) = j true (f true d))
    (b : B →* H) (hb : ∀ i d, l i (k i d) = b d)
    (extG : Extends f j (Equiv.Perm (PingAction.Space B)))
    (extH : Extends k l (unitary (Alg G)))
    (genG : Subgroup.closure (letters j) = ⊤)
    (genH : Subgroup.closure (letters l) = ⊤)
    (e : ∀ i, Iso (K i) (F i))
    (fix : ∀ i d, (e i).e (regular (K i) (k i d)).val = (regular (F i) (f i d)).val) :
    ∃ p : Iso H G, ∀ i, ∃ θ : Alg (F i) →⋆ₐ[ℂ] Alg G,
      (∀ a, (state G).positiveMap (θ a) = groupVectorFunctional a.val) ∧
      (∀ y, θ (regular (F i) y).val = (regular G (j i y)).val) ∧
      ∀ x, p.e (regular H (l i x)).val = θ ((e i).e (regular (K i) x).val) := by
  choose u agree trace forward backward lift using fun i =>
    AmalgamMove.realize (j i) (hj i) (f i) (k i) (e i) (fix i)
  obtain ⟨w,hw⟩ := extH u (fun d => by rw [← agree,← agree,ag])
  have he (i x) : w (l i x) = u i x := DFunLike.congr_fun (hw i) x
  obtain ⟨c,hc⟩ := coloring f j hf extG
  have tr := AmalgamTrace.transfer (state G) f j k l (regular G) w hc hf hj
    (fun _ h => groupVectorFunctional_regular_of_ne h)
    (fun i x hx => by simp only [he]; exact trace i x hx)
    (fun i d => by rw [he]; exact agree i d)
    (fun i => by simp only [he]; exact forward i) b hb genH
  have span := AmalgamTotal.total (state G) (regular G) w j genG (RegularBase.total G) (by
    intro i a ha ε hε
    obtain ⟨z,hz⟩ := backward i a ha ε hε
    rw [← hw,StepTransfer.mapped] at hz
    exact ⟨_,hz⟩)
  obtain ⟨p,hp⟩ := identify w tr span
  refine ⟨p,?_⟩
  intro i
  obtain ⟨θ,ht,hg,hu⟩ := lift i
  refine ⟨θ,ht,hg,?_⟩
  intro x
  rw [hp,he,hu]

theorem extend [∀ i, Countable (F i)]
    (f : ∀ i, B →* F i) (j : ∀ i, F i →* G)
    (k : ∀ i, B →* K i) (l : ∀ i, K i →* H)
    (hf : ∀ i, Function.Injective (f i)) (hj : ∀ i, Function.Injective (j i))
    (ag : ∀ d, j false (f false d) = j true (f true d))
    (b : B →* H) (hb : ∀ i d, l i (k i d) = b d)
    (extG : Extends f j (Equiv.Perm (PingAction.Space B)))
    (extH : Extends k l (unitary (Alg G)))
    (genG : Subgroup.closure (letters j) = ⊤)
    (genH : Subgroup.closure (letters l) = ⊤)
    (e : ∀ i, Iso (K i) (F i))
    (fix : ∀ i d, (e i).e (regular (K i) (k i d)).val = (regular (F i) (f i d)).val) :
    ∃ p : Iso H G, ∀ i x y,
      ThreeSteps.gap (state G) (p.e (regular H (l i x)).val) (regular G (j i y)).val =
      dist (column ((e i).e (regular (K i) x).val)) (groupDelta y) := by
  obtain ⟨p,hp⟩ := realize f j k l hf hj ag b hb extG extH genG genH e fix
  refine ⟨p,?_⟩
  intro i x y
  obtain ⟨θ,ht,hg,hu⟩ := hp i
  rw [hu,← hg,← StageDensity.on_group y]
  exact CopyDensity.gap_eq (state G) θ ht _ _

end
end Microstates.AmalgamIso
