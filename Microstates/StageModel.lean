import Microstates.StageCosets
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-! The coset model for (5.2). Each index in I labels one free letter. -/
namespace Microstates.StageModel
open SemidirectProduct
noncomputable section
variable {K I : Type*} [Group K] (D : I → Subgroup K)

abbrev Labels := Σ i, K ⧸ D i

def move (g : K) : Labels D ≃ Labels D where
  toFun x := ⟨x.1,g • x.2⟩
  invFun x := ⟨x.1,g⁻¹ • x.2⟩
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp

def action : K →* MulAut (FreeGroup (Labels D)) where
  toFun g := FreeGroup.freeGroupCongr (move D g)
  map_one' := by
    have h : move D 1 = Equiv.refl _ := by apply Equiv.ext; rintro ⟨i,x⟩; simp [move]
    rw [h,FreeGroup.freeGroupCongr_refl]; rfl
  map_mul' g h := by
    have e : move D (g*h) = (move D h).trans (move D g) := by
      apply Equiv.ext
      rintro ⟨i,x⟩
      simp [move,mul_smul]
    rw [e,← FreeGroup.freeGroupCongr_trans]; rfl

abbrev Stage := FreeGroup (Labels D) ⋊[action D] K

def letter (i : I) : Stage D :=
  inl (FreeGroup.of (⟨i,↑(1:K)⟩ : Labels D))

theorem on_basis (g : K) (i : I) (a : K) :
    action D g (FreeGroup.of ⟨i,↑a⟩) = FreeGroup.of ⟨i,↑(g*a)⟩ := by
  change FreeGroup.map (move D g) (FreeGroup.of _) = _
  rw [FreeGroup.map.of]
  rfl

theorem conjugate (i : I) (a : K) :
    (inl (FreeGroup.of (⟨i,↑a⟩ : Labels D)) : Stage D) =
      inr a * letter D i * inr a⁻¹ := by
  rw [letter,← inl_aut,on_basis,mul_one]

theorem relation (i : I) {g : K} (h : g ∈ D i) :
    Commute (inr g) (letter D i) := by
  have e : ((1:K) : K ⧸ D i) = ↑g := QuotientGroup.eq.mpr (by simpa)
  have u := conjugate D i g
  rw [← e, map_inv] at u
  exact (eq_mul_inv_iff_mul_eq.mp u).symm

variable {H : Type*} [Group H] (f : K →* H) (v : I → H)
    (hv : ∀ i, ∀ g ∈ D i, Commute (f g) (v i))

include hv in
theorem consistent (i : I) (a b : K) (h : (a : K ⧸ D i) = ↑b) :
    f a * v i * (f a)⁻¹ = f b * v i * (f b)⁻¹ := by
  have e := (hv i _ (QuotientGroup.eq.mp h)).eq
  rw [map_mul,map_inv,mul_assoc] at e
  calc
    _ = f a * (v i * (f a)⁻¹) := mul_assoc _ _ _
    _ = _ := by
      have y := congrArg (fun u => f a * u * (f b)⁻¹) e
      simpa only [← mul_assoc, mul_inv_cancel,one_mul,mul_inv_cancel_right] using y.symm

def basisValue (p : Labels D) : H :=
  Quotient.lift (fun a : K => f a * v p.1 * (f a)⁻¹)
    (fun a b e => consistent D f v hv p.1 a b (Quotient.sound e)) p.2

def liftStage : Stage D →* H :=
  SemidirectProduct.lift (FreeGroup.lift (basisValue D f v hv)) f (by
    intro g
    apply FreeGroup.ext_hom
    rintro ⟨i,z⟩
    induction z using QuotientGroup.induction_on with
    | _ a =>
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,on_basis,FreeGroup.lift_apply_of,
        MulAut.conj_apply]
      change f (g*a) * v i * (f (g*a))⁻¹ = f g * (f a * v i * (f a)⁻¹) * (f g)⁻¹
      rw [map_mul,mul_inv_rev]
      simp only [mul_assoc])

theorem lift_base (g : K) : liftStage D f v hv (inr g) = f g :=
  SemidirectProduct.lift_inr _ _ _ _

theorem lift_letter (i : I) : liftStage D f v hv (letter D i) = v i := by
  rw [letter,liftStage,SemidirectProduct.lift_inl,FreeGroup.lift_apply_of]
  change f 1 * v i * (f 1)⁻¹ = _
  simp

theorem unique (u w : Stage D →* H) (ha : ∀ g, u (inr g) = w (inr g))
    (hl : ∀ i, u (letter D i) = w (letter D i)) : u = w := by
  refine SemidirectProduct.hom_ext (FreeGroup.ext_hom _ _ ?_) (MonoidHom.ext ha)
  rintro ⟨i,z⟩
  induction z using QuotientGroup.induction_on with
  | _ a =>
    simp only [MonoidHom.comp_apply,conjugate,map_mul,ha,hl]

open StagePairs
def subgroups (n : ℕ) (i : Fin 3 × Bool) : Subgroup (A n) :=
  if i.2 then StagePairs.D (n+3) (n+1) else StagePairs.D (n+3) n

abbrev G (n : ℕ) := Stage (subgroups n)

end
end Microstates.StageModel
