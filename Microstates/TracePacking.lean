import Microstates.CornerMass
import Microstates.CornerCut
import Mathlib.Tactic.Linarith

namespace Microstates.TracePacking
open CornerMass
variable {A : Type*} [CStarAlgebra A] (τ : Trace (1 : A))

theorem sub (a b : A) : τ.mass (a-b) = τ.mass a - τ.mass b := by
  have h := τ.add (a-b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem pos (p : A) (hp : star p = p) (ep : p*p = p) : 0 ≤ τ.mass p := by
  by_cases hz : p = 0
  · have h := τ.add 0 0
    rw [zero_add] at h
    rw [hz]
    linarith
  have h := τ.pos p (one_mul _) hz
  rw [hp,ep] at h
  exact h.le

theorem diff {p q : A} (sp : star p = p) (ep : p*p = p) (sq : star q = q)
    (eq : q*q = q) (h : p*q = q) :
    star (p-q) = p-q ∧ (p-q)*(p-q) = p-q := by
  have h' : q*p = q := by simpa only [star_mul,sp,sq] using congrArg star h
  exact ⟨by rw [star_sub,sp,sq],by rw [sub_mul,mul_sub,mul_sub,ep,h,h',eq,sub_self,sub_zero]⟩

theorem mono {p q : A} (sp : star p = p) (ep : p*p = p) (sq : star q = q)
    (eq : q*q = q) (h : p*q = q) : τ.mass q ≤ τ.mass p := by
  obtain ⟨s,e⟩ := diff sp ep sq eq h
  have hp := pos τ _ s e
  rw [sub] at hp
  exact sub_nonneg.mp hp

theorem minimum [FiniteDimensional ℂ (Subalgebra.center ℂ A)] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : A, t ∈ Subalgebra.center ℂ A → star t = t →
      t*t = t → t ≠ 0 → δ ≤ τ.mass t := by
  obtain ⟨δ,hd,h⟩ := lower (p := 1) τ (star_one A) (fun t _ _ _ hn => by rwa [mul_one])
  refine ⟨δ,hd,fun t hc hs he hn => ?_⟩
  have hh := h t t hc hs he hn ⟨one_mul _,by rw [hs,he,he],by rw [hs,he,mul_one]⟩
  rwa [hs,he] at hh

end Microstates.TracePacking
