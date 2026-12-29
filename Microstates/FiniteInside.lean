import Microstates.RegularSlices
import Microstates.FinitePermutation
import Microstates.ProjectionConjugacy
import Microstates.FiniteBase
import Microstates.PairedLaw

namespace Microstates.FiniteInside
open CStarAbsorption Complementation StageIdentification CanonicalTrace Multiplicative
  CyclicRoot RegularSlices FreeICC PairedLaw
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G B : Type} [Group G] [Group B] [Fintype B]
set_option maxHeartbeats 2000000

theorem units (g : G) (d : G →* Z) (hd : d g = gen)
    (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite) :
    ∃ r : B →* unitary (Alg G), ∀ b, b ≠ 1 → (state G).positiveMap (r b).val = 0 := by
  obtain ⟨P⟩ := slices g d hd B
  have mv (i : B) : ∃ u : unitary (Alg G), u.val * P.p 1 * star u.val = P.p i :=
    ProjectionConjugacy.conjugate icc (P.adj 1) (P.idem 1) (P.adj i) (P.idem i)
      ((P.weight 1).trans (P.weight i).symm)
  choose u hu using mv
  exact ⟨FinitePermutation.rep P u hu,FinitePermutation.trace P u hu (state G).tracial⟩

omit [Fintype B] in
def joint {A C : Type} [CStarAlgebra A] [CStarAlgebra C] (l : B →* unitary A)
    (r : B →* unitary C) : B →* unitary (A × C) where
  toFun b := ⟨((l b).val,(r b).val),by
    constructor
    · exact Prod.ext (l b).property.1 (r b).property.1
    · exact Prod.ext (l b).property.2 (r b).property.2⟩
  map_one' := Subtype.ext (Prod.ext (congrArg Subtype.val (map_one l))
    (congrArg Subtype.val (map_one r)))
  map_mul' b c := Subtype.ext (Prod.ext (congrArg Subtype.val (map_mul l b c))
    (congrArg Subtype.val (map_mul r b c)))

variable {A C : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra C] [PartialOrder C]

omit [Fintype B] in
theorem extend (τ : FaithfulTracialState A) (σ : FaithfulTracialState C)
    (l : B →* unitary A) (r : B →* unitary C)
    (gen : (⊤ : StarSubalgebra ℂ A).toSubalgebra =
      Algebra.adjoin ℂ (Set.range (fun b => (l b).val)))
    (hr : ∀ b, τ.positiveMap (l b).val = σ.positiveMap (r b).val) :
    ∃ j : A →⋆ₐ[ℂ] C, (∀ x, σ.positiveMap (j x) = τ.positiveMap x) ∧
      ∀ b, j (l b).val = (r b).val := by
  let D := RingDensity.ring (joint l r)
  have hm : Matches τ σ D := by
    intro x hx
    change x ∈ (RingDensity.ring (joint l r)).toSubalgebra.toSubmodule at hx
    rw [RingDensity.span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨b,rfl⟩ := hx; exact hr b
    | zero => simp
    | add _ _ _ _ a b => simp [a,b]
    | smul c _ _ a => simp [a]
  have inc (b : B) : ((l b).val,(r b).val) ∈ D :=
    StarAlgebra.subset_adjoin ℂ _ ⟨b,rfl⟩
  have sur : Function.Surjective (left D) := by
    have hh : (⊤ : StarSubalgebra ℂ A).toSubalgebra ≤ (left D).range.toSubalgebra := by
      rw [gen]
      apply Algebra.adjoin_le
      rintro _ ⟨b,rfl⟩
      exact ⟨⟨_,inc b⟩,rfl⟩
    exact fun x => hh (show x ∈ (⊤ : StarSubalgebra ℂ A).toSubalgebra from trivial)
  have inj : Function.Injective (left D) := by
    intro x y he
    have e := (PairedLaw.zero τ σ D hm (x-y)).mp (by rw [map_sub,he,sub_self])
    rw [map_sub,sub_eq_zero] at e
    exact Subtype.ext (Prod.ext he e)
  let e := StarAlgEquiv.ofBijective (left D) ⟨inj,sur⟩
  refine ⟨(right D).comp (e.symm : A →⋆ₐ[ℂ] D),?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change σ.positiveMap (right D (e.symm (e y))) = _
    rw [e.symm_apply_apply]
    exact (hm _ y.property).symm
  · intro b
    let x : D := ⟨_,inc b⟩
    change right D (e.symm (e x)) = _
    rw [e.symm_apply_apply]; rfl

theorem embed (r : B →* unitary (Alg G))
    (hr : ∀ b, b ≠ 1 → (state G).positiveMap (r b).val = 0) :
    ∃ l : Alg B →⋆ₐ[ℂ] Alg G, (∀ x, (state G).positiveMap (l x) = (state B).positiveMap x) ∧
      ∀ b, l (regular B b).val = (r b).val := by
  apply extend (state B) (state G) (regular B) r
  · exact FiniteBase.generated (state B) (regular B) ⊤ (RegularBase.total B) (fun _ => trivial)
  intro b
  by_cases h : b = 1
  · rw [h,map_one,map_one]
    exact (state B).normalized.trans (state G).normalized.symm
  · rw [character,if_neg h,hr b h]

theorem free {I : Type} [Nontrivial I] :
    ∃ l : Alg B →⋆ₐ[ℂ] Alg (FreeGroup I),
      ∀ x, (state (FreeGroup I)).positiveMap (l x) = (state B).positiveMap x := by
  let i : I := Classical.choice (inferInstance : Nonempty I)
  have icc : ∀ x : FreeGroup I, x ≠ 1 → (conjugates x).Infinite :=
    fun x hx h => hx (FreeICC.trivial x (fun j => FreeICC.power h (FreeGroup.of j)))
  obtain ⟨r,hr⟩ := units (B := B) (FreeGroup.of i) (coord i)
    (by simp [coord,gen]) icc
  obtain ⟨l,hl,_⟩ := embed r hr
  exact ⟨l,hl⟩

end
end Microstates.FiniteInside
