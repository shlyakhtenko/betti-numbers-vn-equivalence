import Microstates.CoreTrace

/-! A derivation along a surjection descends if its trace vanishes. -/
namespace Microstates.DerivationDescent
noncomputable section
variable {A R : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring R] [Algebra ℂ R]
    (τ : A →ₗ[ℂ] ℂ) (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (p : R →ₐ[ℂ] A) (hp : Function.Surjective p)
    (d : R →ₗ[ℂ] A) (hd : ∀ x y, d (x*y) = p x * d y + d x * p y)
    (ht : ∀ x, τ (d x) = 0)
include faith hp hd ht

theorem kernel {x : R} (hx : p x = 0) : d x = 0 := by
  obtain ⟨y,hy⟩ := hp (star (d x))
  apply faith
  simpa [hd,hy,hx] using ht (y*x)

theorem unique {x y : R} (h : p x = p y) : d x = d y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact kernel τ faith p hp d hd ht (by rw [map_sub,h,sub_self])

theorem descend :
    ∃ D : A →ₗ[ℂ] A, (∀ x, D (p x) = d x) ∧
      (∀ a b, D (a*b) = a*D b + D a*b) ∧ ∀ a, τ (D a) = 0 := by
  have surj := hp
  choose f hf using surj
  let D : A →ₗ[ℂ] A := {
    toFun := fun x => d (f x)
    map_add' := by
      intro x y
      rw [← map_add]
      exact unique τ faith p hp d hd ht (by rw [hf,map_add,hf,hf])
    map_smul' := by
      intro r x
      change d (f (r • x)) = r • d (f x)
      rw [← map_smul]
      exact unique τ faith p hp d hd ht (by rw [hf,map_smul,hf]) }
  have e : ∀ x, D (p x) = d x := fun x => unique τ faith p hp d hd ht (hf (p x))
  refine ⟨D,e,?_,fun a => ht (f a)⟩
  intro a b
  obtain ⟨x,rfl⟩ := hp a
  obtain ⟨y,rfl⟩ := hp b
  rw [← map_mul,e,e,e,hd]

end
end Microstates.DerivationDescent
