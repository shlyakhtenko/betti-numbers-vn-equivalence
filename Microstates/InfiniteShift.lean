import Microstates.Regular
import Microstates.LocalWords

namespace Microstates.InfiniteShift
open Complementation LocalWords StageModel SemidirectProduct
noncomputable section

theorem fixed {U : Type*} [Group U] {g : U} (hg : Function.Injective (fun n : ℕ => g^n))
    (v : GroupHilbert U) (h : leftRegular g v = v) : v = 0 := by
  have he (n : ℕ) : leftRegular (g^n) v = v := by
    induction n with
    | zero => rw [pow_zero,leftRegular_one]
    | succ n ih => rw [pow_succ,leftRegular_mul,h,ih]
  apply lp.ext
  funext u
  have hi : Function.Injective (fun n : ℕ => g^n*u) :=
    fun _ _ eq => hg (mul_right_cancel eq)
  have hs : Summable (fun _ : ℕ => ‖v u‖^2) :=
    ((Regular.square_sum v).summable.comp_injective hi).congr fun n => by
      have e := congrArg (fun w : GroupHilbert U => w (g^n*u)) (he n)
      simp only [leftRegular_apply,inv_mul_cancel_left] at e
      simp [Function.comp,e.symm]
  have h0 := (summable_const_iff _).mp hs
  change v u = 0
  simpa using h0

abbrev t : K := Equiv.swap 0 1
def shift : G := inr σ * (x*b) * inr σ * (x*b)⁻¹
def w : FreeGroup (Labels family) :=
  let gen := fun k : K => FreeGroup.of (⟨2,↑k⟩ : Labels family)
  let z := FreeGroup.of (⟨0,↑(1:K)⟩ : Labels family)
  z * gen (σ*t) * (z * gen t)⁻¹

theorem shift_eq : shift = inl w := by
  have e : (inr σ : G) * x = x * inr σ :=
    relation family 0 (g := σ) (show σ 0 = 0 by decide)
  have i : (inr σ : G)⁻¹ = inr σ := by
    rw [← map_inv, show σ⁻¹ = σ by exact Equiv.symm_swap _ _]
  simp only [w,map_mul,map_inv]
  rw [conjugate family 2 (σ*t),conjugate family 2 t]
  simp only [map_inv,map_mul]
  change shift = x * (inr σ * inr t * letter family 2 * (inr σ * inr t)⁻¹) *
    (x * (inr t * letter family 2 * (inr t)⁻¹))⁻¹
  rw [mul_inv_rev (inr σ : G) (inr t),i]
  unfold shift b
  rw [← mul_assoc (inr σ) x,e]
  simp only [mul_assoc,t]

theorem infinite : Function.Injective (fun n : ℕ => shift^n) := by
  classical
  let d : Labels family := ⟨2,↑(σ*t)⟩
  let f := FreeGroup.lift (fun p : Labels family =>
    Multiplicative.ofAdd (if p = d then (1:ℤ) else 0))
  have ne : (⟨2,↑t⟩ : Labels family) ≠ d := by
    intro he
    have eq : (t : K ⧸ H) = ↑(σ*t) :=
      sigma_mk_injective (β := fun i => K ⧸ family i) (i := (2:Fin 3)) he
    have ha : (t⁻¹ * (σ*t)) 0 = 0 := QuotientGroup.eq.mp eq
    exact (show (t⁻¹ * (σ*t)) 0 ≠ 0 by decide) ha
  have e : f w = Multiplicative.ofAdd (1:ℤ) := by
    have ne' : (⟨0,↑(1:K)⟩ : Labels family) ≠ d :=
      fun he => (by decide : (0:Fin 3) ≠ 2) (congrArg Sigma.fst he)
    simp [w,f,FreeGroup.lift_apply_of,ne,ne']
    rfl
  intro m n eq
  dsimp only at eq
  rw [shift_eq,← map_pow,← map_pow] at eq
  have y := congrArg f (inl_injective eq)
  rw [map_pow,map_pow,e] at y
  simpa using congrArg Multiplicative.toAdd y

end
end Microstates.InfiniteShift
