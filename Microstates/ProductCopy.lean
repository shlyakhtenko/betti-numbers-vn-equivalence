import Microstates.AlternatingTrace

namespace Microstates.ProductCopy
open CStarAbsorption WordAAP
open scoped ComplexOrder
noncomputable section
variable {D F K A : Type} [Group D] [Group F] [Group K]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
  (v : D × F →* unitary A) (u : K →* unitary A)
local notation "t" => (τ.positiveMap)
local notation "J" => (MonoidHom.inr D F)

theorem commute
    (hd : denseIn τ (v.comp J) (Set.range fun x => (u x).val)) (d : D) (x : K) :
    Commute (v (d,1)) (u x) := by
  have e (g : F) : (v (d,1)).val * ((v.comp J) g).val = ((v.comp J) g).val * (v (d,1)).val := by
    have he : (d,1)*(1,g) = (1,g)*(d,1) := by simp
    have h := congrArg v he
    rw [map_mul,map_mul] at h
    exact congrArg Subtype.val h
  have test (y : A) : t (y * ((v (d,1)).val * (u x).val - (u x).val * (v (d,1)).val)) = 0 := by
    rw [mul_sub,← mul_assoc,← mul_assoc y ((u x).val),map_sub,τ.tracial (y * (u x).val),
      ← mul_assoc,← map_sub,← sub_mul]
    refine AlternatingTrace.vanish τ _ hd ⟨x,rfl⟩ _ ?_
    intro g
    rw [sub_mul,map_sub,mul_assoc,e,← mul_assoc,τ.tracial,← mul_assoc,sub_self]
  apply Subtype.ext
  exact sub_eq_zero.mp (τ.faithful _ (test _))

variable (hc : ∀ d : D, ∀ x : K, Commute (v (d,1)) (u x))

def product (h : ∀ d : D, ∀ x : K, Commute (v (d,1)) (u x)) : D × K →* unitary A where
  toFun p := v (p.1,1) * u p.2
  map_one' := by change v 1 * u 1 = 1; rw [map_one,map_one,one_mul]
  map_mul' p q := by
    change v (p.1*q.1,1) * u (p.2*q.2) = v (p.1,1) * u p.2 * (v (q.1,1) * u q.2)
    rw [show (p.1*q.1,(1:F)) = (p.1,1)*(q.1,1) by simp,map_mul,map_mul,mul_assoc,
      ← mul_assoc (v (q.1,1)),(h q.1 p.2).eq]
    simp only [mul_assoc]

theorem trace
    (hd : denseIn τ (v.comp J) (Set.range fun x => (u x).val))
    (hv : ∀ g, g ≠ 1 → t (v g).val = 0)
    (hu : ∀ x, x ≠ 1 → t (u x).val = 0) (p : D × K) (hp : p ≠ 1) :
    t (product v u hc p).val = 0 := by
  rcases p with ⟨d,x⟩
  change t ((v (d,1)).val * (u x).val) = 0
  by_cases he : d = 1
  · subst d
    change t ((v 1).val * (u x).val) = 0
    rw [map_one]
    change t (1 * (u x).val) = 0
    rw [one_mul]
    exact hu _ (fun h => hp (Prod.ext rfl h))
  refine AlternatingTrace.vanish τ _ hd ⟨x,rfl⟩ _ ?_
  intro g
  have h := hv ((d,1)*(1,g)) (fun h => he (by simpa using congrArg Prod.fst h))
  rw [map_mul] at h
  exact h

end
end Microstates.ProductCopy
