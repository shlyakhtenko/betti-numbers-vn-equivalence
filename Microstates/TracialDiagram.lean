import Microstates.CenteredProduct
import Microstates.CopyDensity
import Microstates.PairAmalgam

/-! Concrete tracial realizations of countable group amalgams over a finite group. -/
namespace Microstates.TracialDiagram
open Complementation CStarAbsorption StageIdentification CanonicalTrace WordAAP
  PairAmalgam AmalgamColor AmalgamForm ThreeSteps StageTests
open scoped ComplexOrder
noncomputable section
variable {B P Q G : Type} [Group B] [Group P] [Group Q] [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 2200000
variable (m : Diagram B P Q G)

theorem generate (S : StarSubalgebra ℂ (Alg G))
    (hs : ∀ i x, (regular G (maps m.p m.q i x)).val ∈ S)
    (a : Alg G) (ε : ℝ) (he : 0 < ε) : ∃ y ∈ S, gap (state G) y a < ε := by
  have all (g : G) : (regular G g).val ∈ S := by
    have hg : g ∈ Subgroup.closure (letters (maps m.p m.q)) := by
      rw [PairAmalgam.generate m]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,u,rfl⟩ := hx
      exact hs i u
    | one => rw [map_one]; exact S.one_mem
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact star_mem hx
  obtain ⟨c,hc⟩ := RegularBase.total G a (Set.mem_univ _) ε he
  refine ⟨_,?_,hc⟩
  unfold eval Finsupp.sum
  exact S.sum_mem (fun g _ => S.smul_mem (all g) _)

/-- Both factors embed with their traces, generate in L², and have vanishing
mixed centered moments against every element of the group basis of L(B). -/
def Realized : Prop :=
  ∃ θ : ∀ i, Alg (sides P Q i) →⋆ₐ[ℂ] Alg G,
    (∀ i, Function.Injective (θ i)) ∧
    (∀ i a, groupVectorFunctional (θ i a).val = groupVectorFunctional a.val) ∧
    (∀ i g, θ i (regular (sides P Q i) g).val = (regular G (maps m.p m.q i g)).val) ∧
    (∀ S : StarSubalgebra ℂ (Alg G), (∀ i, Set.range (θ i) ⊆ S) →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap (state G) y a < ε) ∧
    ∀ i w, CenteredProduct.Word (state G) (base m.a m.b) (maps m.p m.q)
      (regular G) (fun i => Set.range (θ i)) i w →
      ∀ b, (state G).positiveMap ((regular G (m.p (m.a b))).val * w) = 0

theorem realize [Fintype B] [Countable P] [Countable Q]
    (ha : Function.Injective m.a) (hb : Function.Injective m.b)
    (hp : Function.Injective m.p) (hq : Function.Injective m.q) : Realized m := by
  let f := base m.a m.b
  let j := maps m.p m.q
  have hf : ∀ i, Function.Injective (f i) := fun | false => ha | true => hb
  have hj : ∀ i, Function.Injective (j i) := fun | false => hp | true => hq
  choose θ inj tr hg using fun i => SubgroupCopy.embedding (j i) (hj i)
  refine ⟨θ,inj,tr,hg,?_,?_⟩
  · intro S hs
    exact generate m S (fun i x => hs i ⟨_,hg i x⟩)
  intro i w hw b
  obtain ⟨c,hc⟩ := coloring f j hf (PairAmalgam.extend m _)
  have hd (k : Bool) : denseIn (state G) ((regular G).comp (j k)) (Set.range (θ k)) := by
    have eq : (regular G).comp (j k) = CopyDensity.units (θ k) := by
      apply MonoidHom.ext
      exact fun g => Subtype.ext (hg k g).symm
    rw [eq]
    exact CopyDensity.total _ _ (tr k) (Set.Subset.refl _)
  have he : m.p (m.a b) = j i (f i b) := by cases i; rfl; exact m.agree _
  rw [he]
  exact CenteredProduct.vanish (state G) f j (regular G) _ hc hf hj
    (fun _ h => groupVectorFunctional_regular_of_ne h) hd hw b

end
end Microstates.TracialDiagram
