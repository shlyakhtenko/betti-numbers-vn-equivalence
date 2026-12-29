import Microstates.FreePair
import Microstates.DoubleFree
import Microstates.FiniteInside
import Microstates.FiniteAlignment

namespace Microstates.FreePartner
open CStarAbsorption Complementation StageIdentification CanonicalTrace
  FreePair FreeICC ShuffleDiagram
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G B : Type} [Group G] [Group B] [Fintype B]
abbrev F := FreeGroup ℕ
set_option maxHeartbeats 2200000

theorem copies (i : T F →* G) (hi : Function.Injective i) :
    ∃ (l : Alg B →⋆ₐ[ℂ] Alg G) (r : Alg F →⋆ₐ[ℂ] Alg G),
      (∀ a, (state G).positiveMap (l a) = (state B).positiveMap a) ∧
      (∀ a, (state G).positiveMap (r a) = (state F).positiveMap a) ∧
      Independent (state G) l r := by
  letI : Countable F := by unfold F FreeGroup; infer_instance
  obtain ⟨l,r,_,_,tl,tr,_,hf⟩ := ScalarSeparation.realize _ (ScalarDiagram.free F F)
  obtain ⟨a,ha⟩ := FiniteInside.free (B := B) (I := ℕ)
  obtain ⟨θ,_,ht,_⟩ := SubgroupCopy.embedding i hi
  refine ⟨θ.comp (l.comp a),θ.comp r,fun x =>
    (ht _).trans ((tl _).trans (ha x)),fun x => (ht _).trans (tr x),?_⟩
  exact FreePair.transport (state (T F)) (state G) _ _ (FreePair.restrict _ _ _
    (fromCompressed _ _ _ hf) a) θ ht

theorem prescribed (i : T F →* G) (hi : Function.Injective i)
    (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite)
    (m : Alg B →⋆ₐ[ℂ] Alg G) (hm : ∀ a, (state G).positiveMap (m a) = (state B).positiveMap a) :
    ∃ r : Alg F →⋆ₐ[ℂ] Alg G, (∀ a, (state G).positiveMap (r a) = (state F).positiveMap a) ∧
      Independent (state G) m r := by
  obtain ⟨l,r,tl,tr,hf⟩ := copies (B := B) i hi
  obtain ⟨u,hu⟩ := FiniteAlignment.align icc l m (fun x => (tl x).trans (hm x).symm)
  let v : Alg G →⋆ₐ[ℂ] Alg G := Unitary.conjStarAlgAut ℂ (Alg G) u
  have tv (x : Alg G) : (state G).positiveMap (v x) = (state G).positiveMap x := by
    change (state G).positiveMap (u.val * x * star u.val) = _
    rw [(state G).tracial,← mul_assoc,u.property.1,one_mul]
  have eq : v.comp l = m := DFunLike.ext _ _ hu
  refine ⟨v.comp r,fun x => (tv _).trans (tr x),?_⟩
  have k := FreePair.transport _ _ _ _ hf v tv
  exact Eq.mp (congrArg (fun z => Independent (state G) z (v.comp r)) eq) k

def HasPartner (m : Alg B →⋆ₐ[ℂ] Alg G) : Prop :=
  ∃ r : Alg F →⋆ₐ[ℂ] Alg G, (∀ a, (state G).positiveMap (r a) = (state F).positiveMap a) ∧
    Independent (state G) m r

omit [Fintype B] in
theorem freeIcc {I : Type} [Nontrivial I] (x : FreeGroup I) (hx : x ≠ 1) :
    (conjugates x).Infinite :=
  fun h => hx (FreeICC.trivial x (fun j => FreeICC.power h (FreeGroup.of j)))

theorem rankTwo (m : Alg B →⋆ₐ[ℂ] Alg CountableInside.T)
    (hm : ∀ a, (state CountableInside.T).positiveMap (m a) = (state B).positiveMap a) :
    HasPartner m :=
  prescribed _ DoubleFree.inside freeIcc m hm

theorem countableRank (m : Alg B →⋆ₐ[ℂ] Alg F)
    (hm : ∀ a, (state F).positiveMap (m a) = (state B).positiveMap a) :
    HasPartner m :=
  prescribed _ DoubleFree.injective freeIcc m hm

end
end Microstates.FreePartner
