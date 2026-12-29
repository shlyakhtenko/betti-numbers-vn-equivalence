import Microstates.FiniteTraceBasis

namespace Microstates.BasisAverage
open CStarAbsorption FiniteTraceBasis
open scoped ComplexOrder
noncomputable section
variable {C A I : Type} [CStarAlgebra C] [CStarAlgebra A] [Fintype I]
    (u v : C →⋆ₐ[ℂ] A)

def units : unitary C →* unitary A where
  toFun b := ⟨u b.val,by
    constructor
    · rw [← map_star,← map_mul,b.property.1,map_one]
    · rw [← map_star,← map_mul,b.property.2,map_one]⟩
  map_one' := Subtype.ext (map_one u)
  map_mul' b c := Subtype.ext (map_mul u _ _)

theorem extend (x : A) (h : ∀ b : unitary C, u b.val * x = x * v b.val)
    (a : C) : u a * x = x * v a := by
  have ha : a ∈ Submodule.span ℂ (unitary C : Set C) := by
    rw [CStarAlgebra.span_unitary]; trivial
  induction ha using Submodule.span_induction with
  | mem y hy => exact h ⟨y,hy⟩
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,add_mul,mul_add,h,k]
  | smul c _ _ h => rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,h]

theorem supports (e : I → C) (p q y : A)
    (hp : p*p=p) (hq : q*q=q) (hs : star p = p)
    (hc : ∀ b : unitary C, u b.val * p = p * u b.val)
    (hd : ∀ b : unitary C, v b.val * q = q * v b.val) :
    let r := average u v e (q*y*p)
    q*r = r ∧ r*p = r := by
  unfold average
  dsimp only
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← mul_assoc,← extend v v q hd]
    rw [mul_assoc (v (e i)) q,← mul_assoc q (q*y),← mul_assoc q q,hq]
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg star (extend u u p hc (e i))
    simp only [star_mul,hs] at h
    rw [mul_assoc,← h,← mul_assoc,mul_assoc (v (e i)) (q*y*p) p]
    simp only [mul_assoc,hp]

variable (t : A →ₗ[ℂ] ℂ)

theorem coefficients (p q : A)
    (he : ∀ b : unitary C, t (star (v b.val * q)) = t (star (u b.val * p))) (a : C) :
    t (star (v a * q)) = t (star (u a * p)) := by
  have ha : a ∈ Submodule.span ℂ (unitary C : Set C) := by
    rw [CStarAlgebra.span_unitary]; trivial
  induction ha using Submodule.span_induction with
  | mem y hy => exact he ⟨y,hy⟩
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add,add_mul,star_add,h,k]
  | smul c _ _ h => simp only [map_smul,smul_mul_assoc,star_smul,h]

theorem nonzero [PartialOrder C] (γ : FaithfulTracialState C)
    {e : I → C} (h : Expands γ e) (p : A) (hs : star p = p) (hn : t p ≠ 0) :
    ∃ i, t (star (u (e i)*p)) ≠ 0 := by
  by_contra! hz
  have he := congrArg (fun a => t (star (u a*p))) (h 1)
  simp only [map_sum,Finset.sum_mul,map_smul,smul_mul_assoc,star_sum,star_smul,hz,
    smul_zero,Finset.sum_const_zero,map_one,one_mul,hs] at he
  exact hn he.symm

end
end Microstates.BasisAverage
