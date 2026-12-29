import CStarAbsorption.FreeProductDerivation

/-! # Induction on factors in an algebraic free product -/
namespace CStarAbsorption
open LinearAlgebra

variable {I : Type*} [DecidableEq I] (B : I → Type*)
  [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)]

theorem freeProduct_subalgebra_eq_top (S : Subalgebra ℂ (FreeProduct ℂ B))
    (hS : ∀ i a, FreeProduct.ι ℂ B i a ∈ S) : S = ⊤ := by
  let f : FreeProduct ℂ B →ₐ[ℂ] S :=
    FreeProduct.lift ℂ B (fun {i} => (FreeProduct.ι ℂ B i).codRestrict S (hS i))
  have hf (i : I) (a : B i) : f (FreeProduct.ι ℂ B i a) =
      (FreeProduct.ι ℂ B i).codRestrict S (hS i) a :=
    DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ B
      (fun {i} => (FreeProduct.ι ℂ B i).codRestrict S (hS i))) a
  have he : S.val.comp f = AlgHom.id ℂ (FreeProduct ℂ B) := by
    calc
      _ = FreeProduct.lift ℂ B (fun {i} => FreeProduct.ι ℂ B i) := by
        apply FreeProduct.lift_unique
        intro i
        apply AlgHom.ext
        intro a
        change (f (FreeProduct.ι ℂ B i a) : FreeProduct ℂ B) = FreeProduct.ι ℂ B i a
        rw [hf]
        rfl
      _ = _ := (FreeProduct.lift_unique ℂ B (fun {i} => FreeProduct.ι ℂ B i)
        (AlgHom.id ℂ (FreeProduct ℂ B)) (fun i => rfl)).symm
  apply top_unique
  intro x _
  have hx := (f x).property
  have hx' := DFunLike.congr_fun he x
  change (f x : FreeProduct ℂ B) = x at hx'
  rwa [hx'] at hx

theorem freeProduct_induction {P : FreeProduct ℂ B → Prop}
    (hscalar : ∀ c : ℂ, P (algebraMap ℂ (FreeProduct ℂ B) c))
    (hfactor : ∀ i a, P (FreeProduct.ι ℂ B i a))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) (x : FreeProduct ℂ B) : P x := by
  let S : Subalgebra ℂ (FreeProduct ℂ B) :=
    { carrier := {x | P x}
      algebraMap_mem' := hscalar
      add_mem' := hadd _ _
      mul_mem' := hmul _ _ }
  have hS : S = ⊤ := freeProduct_subalgebra_eq_top B S hfactor
  have hx : x ∈ S := by rw [hS]; trivial
  exact hx

end CStarAbsorption
