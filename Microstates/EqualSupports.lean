import Microstates.MoveModel
import Microstates.ProjectionConjugacy

/-! For an ICC group factor as old algebra, only the individual support
traces matter. All copies of equal weight may use the same corner. -/
namespace Microstates.EqualSupports
open scoped ComplexOrder
open CStarAbsorption Complementation CanonicalTrace StageIdentification FreeICC AttachmentModel
noncomputable section
variable {A C M I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [PartialOrder C] [CStarAlgebra M] [PartialOrder M]
    {γ : FaithfulTracialState C} {μ : FaithfulTracialState M}
    {τ : FaithfulTracialState A} {w : I → ℂ}

theorem support {p : I → C} (h : Realizes γ μ p w τ) (i : I) :
    star (p i) = p i ∧ p i * p i = p i ∧ γ.positiveMap (p i) = w i := by
  obtain ⟨l,f,hf,hl,hp,ht⟩ := h
  have inj : Function.Injective l := by
    intro x y e
    apply sub_eq_zero.mp
    apply γ.faithful
    rw [← hl,map_mul l,map_star l,map_sub l,e,sub_self,mul_zero,map_zero]
  refine ⟨inj ?_,inj ?_,?_⟩
  · rw [map_star l,hp,← hf.adj,star_one]
  · rw [map_mul l,hp,← hf.mult,mul_one]
  · rw [← hl,hp,ht,μ.normalized,mul_one]

variable {G : Type} [Group G]
local instance : IsClosed (Alg G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra G)
local instance : StarOrderedRing (Alg G) := vonNeumannStarOrderedRing (groupVonNeumannAlgebra G)

theorem replaceSupports (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite)
    {p q : I → Alg G} (h : Realizes (state G) μ p w τ)
    (hq : ∀ i, star (q i) = q i ∧ q i * q i = q i ∧ (state G).positiveMap (q i) = w i) :
    Realizes (state G) μ q w τ := by
  apply MoveModel.move τ (state G) μ h
  intro i
  obtain ⟨sp,ep,tp⟩ := support h i
  obtain ⟨sq,eq,tq⟩ := hq i
  exact ProjectionConjugacy.conjugate icc sp ep sq eq (tp.trans tq.symm)

theorem common (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite)
    {p : I → Alg G} {c : ℂ} (h : Realizes (state G) μ p (fun _ => c) τ) (i : I) :
    Realizes (state G) μ (fun _ : I => p i) (fun _ => c) τ :=
  replaceSupports icc h (fun _ => support h i)

end
end Microstates.EqualSupports
