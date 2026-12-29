import Microstates.CornerWord
import CStarAbsorption.FreeMomentUniqueness

/-! Compare the laws of a corner using the unital free marginal theorem.
The ambient algebra can be a product of two candidate realizations. -/
namespace Microstates.CornerMarginal
open CStarAbsorption CornerWord
open scoped ComplexOrder
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R] (p : R)

structure Piece where
  space : Submodule ℂ R
  unit : p ∈ space
  mult : ∀ x y, x ∈ space → y ∈ space → x*y ∈ space
  supp : ∀ x, x ∈ space → p*x = x ∧ x*p = x

variable {p} (S : Piece p)

def unital : Subalgebra ℂ R where
  carrier := {x | p*x = x*p ∧ p*x ∈ S.space}
  algebraMap_mem' c := by
    refine ⟨(Algebra.commutes c p).symm,?_⟩
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]
    exact S.space.smul_mem c S.unit
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    rw [Set.mem_setOf_eq,mul_add,add_mul]
    exact ⟨by rw [hx,hy],add_mem sx sy⟩
  mul_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    refine ⟨by rw [← mul_assoc,hx,mul_assoc,hy,← mul_assoc],?_⟩
    have m := S.mult _ _ sx sy
    rwa [← mul_assoc,(S.supp _ sx).2,mul_assoc] at m

theorem includePiece {x : R} (h : x ∈ S.space) : x ∈ unital S :=
  ⟨(S.supp x h).1.trans (S.supp x h).2.symm,by rw [(S.supp x h).1]; exact h⟩

def restrictTrace (p : R) (φ : R →ₗ[ℂ] ℂ) : R →ₗ[ℂ] ℂ :=
  (φ p)⁻¹ • (φ.comp (LinearMap.mul ℂ R p))

theorem restrict_apply (φ : R →ₗ[ℂ] ℂ) (x : R) :
    restrictTrace p φ x = (φ p)⁻¹ * φ (p*x) := rfl

variable {A : Type} [CStarAlgebra A] [PartialOrder A] (τ : FaithfulTracialState A)
  (f : R →ₐ[ℂ] A) (s : Bool → Piece p) (T : Bool → Set A)
local notation "t" => τ.positiveMap

theorem transfer (hn : t (f p) ≠ 0) (h : ∀ i x, x ∈ (s i).space → f x ∈ T i)
    (hf : Free τ T) :
    FreeFactorFamily (fun i => unital (s i))
      (restrictTrace p (τ.positiveMap.toLinearMap.comp f.toLinearMap)) := by
  let φ := τ.positiveMap.toLinearMap.comp f.toLinearMap
  have go {j x} (hw : CenteredReducedWord (fun i => unital (s i)) (restrictTrace p φ) j x) :
      (j = none ∧ x = 1) ∨ ∃ i, j = some i ∧ Alternating τ T i (f (p*x)) := by
    induction hw with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons i a ha hc _ ne ih =>
      have g : p*a ∈ (s i).space := ha.2
      have z : t (f (p*a)) = 0 :=
        (mul_eq_zero.mp ((restrict_apply φ a).symm.trans hc)).resolve_left (inv_ne_zero hn)
      refine Or.inr ⟨i,rfl,?_⟩
      rcases ih with ⟨_,rfl⟩ | ⟨k,rfl,hk⟩
      · rw [mul_one]; exact .single i _ (h i _ g) z
      · rw [← mul_assoc,← ((s i).supp _ g).2,mul_assoc (p*a),map_mul]
        exact .cons _ (h i _ g) z (fun e => ne (congrArg some e.symm)) hk
  intro i x hx
  obtain ⟨k,_,hk⟩ := (go hx).resolve_left (by simp)
  change (t (f p))⁻¹ * t (f (p*x)) = 0
  rw [hf hk,mul_zero]

end
end Microstates.CornerMarginal
