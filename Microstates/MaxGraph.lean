import Microstates.PartialPolar
import Mathlib.Order.Zorn

/-! Maximal graphs of isometries respecting a prescribed family of operator pairs. -/
namespace Microstates.MaxGraph
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H
local notation "Graph" => Submodule ℂ (H × H)

/-- The two coordinates have equal norms and transform together. -/
def Good (R : Op → Op → Prop) (M : Graph) : Prop :=
  ∀ z ∈ M, ‖z.1‖ = ‖z.2‖ ∧ ∀ A B, R A B → (A z.1, B z.2) ∈ M

theorem exists_maximal (R : Op → Op → Prop) : ∃ M, Maximal (Good R) M := by
  have hb : Good R ⊥ := by
    intro z hz
    change z = 0 at hz
    subst z
    simp
  suffices ∃ M, ⊥ ≤ M ∧ Maximal (Good R) M by
    obtain ⟨M,_,hm⟩ := this
    exact ⟨M,hm⟩
  refine zorn_le_nonempty₀ {M | Good R M} ?_ ⊥ hb
  intro c hc hchain x hx
  haveI : Nonempty c := ⟨⟨x,hx⟩⟩
  refine ⟨sSup c, ?_,fun _ => le_sSup⟩
  intro z hz
  obtain ⟨p,hp⟩ := (Submodule.mem_iSup_of_directed _ hchain.directed).mp
    (sSup_eq_iSup' c ▸ hz)
  obtain ⟨hn,he⟩ := hc p.property z hp
  exact ⟨hn,fun A B h => (le_sSup p.property : p.val ≤ sSup c) (he A B h)⟩

theorem enlarge {R : Op → Op → Prop} {M N : Graph}
    (hm : Good R M) (hn : Good R N)
    (ho : ∀ x ∈ M, ∀ y ∈ N, inner ℂ x.1 y.1 = 0 ∧ inner ℂ x.2 y.2 = 0) :
    Good R (M ⊔ N) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨h₁,h₂⟩ := ho x hx y hy
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq,sq,Prod.fst_add,Prod.snd_add,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₁,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₂,
      (hm x hx).1,(hn y hy).1]
  · intro A B h
    exact Submodule.mem_sup.mpr ⟨_,(hm x hx).2 A B h,_,(hn y hy).2 A B h,
      by simp [Prod.mk_add_mk]⟩

variable [CompleteSpace H]

theorem exhausted {R : Op → Op → Prop} {M : Graph} (hm : Maximal (Good R) M)
    (D : Op) (hc : ∀ A B, R A B → Commute ((adjoint D).comp D) A)
    (he : ∀ A B, R A B → ∀ x, D (A x) = B (D x))
    (ho : ∀ z ∈ M, D z.1 = 0 ∧ adjoint D z.2 = 0) : D = 0 := by
  let W := PartialPolar.modulus D
  let N := LinearMap.range (W.toLinearMap.prod D.toLinearMap)
  have hn : Good R N := by
    rintro _ ⟨x,rfl⟩
    refine ⟨Polar.norm_sqrt_adjoint_comp D x,fun A B h => ⟨A x,?_⟩⟩
    exact Prod.ext (DFunLike.congr_fun (PartialPolar.commute_modulus D (hc A B h)).eq x)
      (he A B h x)
  have ortho : ∀ x ∈ M, ∀ y ∈ N, inner ℂ x.1 y.1 = 0 ∧ inner ℂ x.2 y.2 = 0 := by
    rintro x hx _ ⟨y,rfl⟩
    obtain ⟨hl,hr⟩ := ho x hx
    change inner ℂ x.1 (W y) = 0 ∧ inner ℂ x.2 (D y) = 0
    have hs : adjoint W = W := by
      rw [← star_eq_adjoint]
      exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hw : W x.1 = 0 := by
      change x.1 ∈ (PartialPolar.modulus D).ker
      rw [PartialPolar.ker_modulus]
      exact hl
    rw [← adjoint_inner_left,hs,hw,inner_zero_left,← adjoint_inner_left,hr,inner_zero_left]
    exact ⟨rfl,rfl⟩
  have hle : N ≤ M := le_sup_right.trans (hm.2 (enlarge hm.1 hn ortho) le_sup_left)
  apply ContinuousLinearMap.ext
  intro y
  have hy : (W y,D y) ∈ N := ⟨y,rfl⟩
  exact inner_self_eq_zero.mp (ortho _ (hle hy) _ hy).2

end Microstates.MaxGraph
