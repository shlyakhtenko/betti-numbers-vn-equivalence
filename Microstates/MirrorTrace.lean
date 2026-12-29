import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Microstates.MirrorTrace
open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

def Matches (S : Set Op) (ξ : H) (A : Op) : Prop :=
  ∃ B : Op, A ξ = B ξ ∧ star A ξ = star B ξ ∧
    ∀ T ∈ S, Commute T B ∧ Commute T (star B)

variable (S : Set (H →L[ℂ] H)) (ξ : H)

theorem through {B : Op} (h : ∀ T ∈ S, Commute T B ∧ Commute T (star B))
    {x : Op} (hx : x ∈ StarAlgebra.adjoin ℂ S) : Commute x B ∧ Commute x (star B) := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact ⟨Algebra.commutes _ _,Algebra.commutes _ _⟩
  | add _ _ _ _ a b => exact ⟨a.1.add_left b.1,a.2.add_left b.2⟩
  | mul _ _ _ _ a b => exact ⟨a.1.mul_left b.1,a.2.mul_left b.2⟩
  | star _ _ a =>
    constructor
    · simpa only [Commute,SemiconjBy,star_mul,star_star] using congrArg star a.2.eq.symm
    · simpa only [Commute,SemiconjBy,star_mul] using congrArg star a.1.eq.symm

theorem extend (h : ∀ x ∈ S, Matches S ξ x) {x : Op} (hx : x ∈ StarAlgebra.adjoin ℂ S) :
    Matches S ξ x := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    refine ⟨_,rfl,rfl,fun T _ => ⟨(Algebra.commutes _ _).symm,?_⟩⟩
    rw [← algebraMap_star_comm]
    exact (Algebra.commutes _ _).symm
  | add x y _ _ a b =>
    obtain ⟨X,e,f,c⟩ := a
    obtain ⟨Y,i,j,d⟩ := b
    refine ⟨X+Y,by simp only [add_apply,e,i],by simp only [star_add,add_apply,f,j],?_⟩
    intro T ht
    rw [star_add]
    exact ⟨(c T ht).1.add_right (d T ht).1,(c T ht).2.add_right (d T ht).2⟩
  | star x _ a =>
    obtain ⟨X,e,f,c⟩ := a
    refine ⟨star X,f,by rw [star_star,star_star,e],?_⟩
    intro T ht
    rw [star_star]
    exact (c T ht).symm
  | mul x y hx hy a b =>
    obtain ⟨X,e,f,c⟩ := a
    obtain ⟨Y,i,j,d⟩ := b
    refine ⟨Y*X,?_,?_,?_⟩
    · rw [mul_apply,i,← mul_apply,(through S d hx).1.eq,mul_apply,e,mul_apply]
    · rw [star_mul,star_mul,mul_apply,f,← mul_apply,(through S c (star_mem hy)).2.eq,
        mul_apply,j,mul_apply]
    · intro T ht
      rw [star_mul]
      exact ⟨(d T ht).1.mul_right (c T ht).1,(c T ht).2.mul_right (d T ht).2⟩

theorem cycle (h : ∀ x ∈ S, Matches S ξ x) {x y : Op} (hx : x ∈ StarAlgebra.adjoin ℂ S)
    (hy : y ∈ Set.centralizer (Set.centralizer (StarAlgebra.adjoin ℂ S : Set Op))) :
    ⟪ξ,x (y ξ)⟫_ℂ = ⟪ξ,y (x ξ)⟫_ℂ := by
  obtain ⟨B,e,f,c⟩ := extend S ξ h hx
  have hb : B*y = y*B := hy B (fun z hz => (through S c hz).1.eq)
  rw [← adjoint_inner_left,← star_eq_adjoint,f,star_eq_adjoint,adjoint_inner_left,
    ← mul_apply,hb,mul_apply,e]

end Microstates.MirrorTrace
