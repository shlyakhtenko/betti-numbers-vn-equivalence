import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic

/-! # Additive cocycles on a free group from prescribed generator values -/
namespace CStarAbsorption
variable {ι V : Type*} [AddCommGroup V]

def additiveActionAsMultiplicative (ρ : FreeGroup ι →* AddAut V) :
    FreeGroup ι →* MulAut (Multiplicative V) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (ρ g v.toAdd)
      invFun := fun v => Multiplicative.ofAdd ((ρ g).symm v.toAdd)
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_mul' := fun v w => (ρ g).map_add v.toAdd w.toAdd }
  map_one' := by ext v; change ρ 1 v.toAdd = v.toAdd; simp
  map_mul' g h := by ext v; change ρ (g * h) v.toAdd = ρ g (ρ h v.toAdd); rw [map_mul]; rfl

def freeCocycleLift (ρ : FreeGroup ι →* AddAut V) (v : ι → V) :
    FreeGroup ι →* Multiplicative V ⋊[additiveActionAsMultiplicative ρ] FreeGroup ι :=
  FreeGroup.lift (fun i => ⟨Multiplicative.ofAdd (v i), FreeGroup.of i⟩)

theorem freeCocycleLift_right (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (g : FreeGroup ι) : (freeCocycleLift ρ v g).right = g := by
  have he : SemidirectProduct.rightHom.comp (freeCocycleLift ρ v) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp [freeCocycleLift, SemidirectProduct.rightHom]
  exact DFunLike.congr_fun he g

def freeCocycle (ρ : FreeGroup ι →* AddAut V) (v : ι → V) (g : FreeGroup ι) : V :=
  (freeCocycleLift ρ v g).left.toAdd

theorem freeCocycle_one (ρ : FreeGroup ι →* AddAut V) (v : ι → V) :
    freeCocycle ρ v 1 = 0 := by
  simp [freeCocycle]

theorem freeCocycle_of (ρ : FreeGroup ι →* AddAut V) (v : ι → V) (i : ι) :
    freeCocycle ρ v (FreeGroup.of i) = v i := by
  simp [freeCocycle, freeCocycleLift]

theorem freeCocycle_mul (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (g h : FreeGroup ι) : freeCocycle ρ v (g * h) = freeCocycle ρ v g + ρ g (freeCocycle ρ v h) := by
  simp only [freeCocycle, map_mul, SemidirectProduct.mul_left, freeCocycleLift_right]
  rfl

theorem freeCocycle_unique (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (c : FreeGroup ι → V) (hc0 : c 1 = 0)
    (hcm : ∀ g h, c (g * h) = c g + ρ g (c h))
    (hcv : ∀ i, c (FreeGroup.of i) = v i) : c = freeCocycle ρ v := by
  let ψ : FreeGroup ι →* Multiplicative V ⋊[additiveActionAsMultiplicative ρ] FreeGroup ι :=
    { toFun := fun g => ⟨Multiplicative.ofAdd (c g), g⟩
      map_one' := by apply SemidirectProduct.ext <;> simp [hc0]
      map_mul' := fun g h => by
        apply SemidirectProduct.ext
        · exact hcm g h
        · rfl }
  have he : ψ = freeCocycleLift ρ v := by
    apply FreeGroup.ext_hom
    intro i
    simp [ψ, freeCocycleLift, hcv]
  exact funext (fun g => congrArg (fun x => x.left.toAdd) (DFunLike.congr_fun he g))

theorem freeCocycle_inv (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (g : FreeGroup ι) : freeCocycle ρ v g⁻¹ = -ρ g⁻¹ (freeCocycle ρ v g) := by
  have he := freeCocycle_mul ρ v g⁻¹ g
  rw [inv_mul_cancel, freeCocycle_one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

/-- A coboundary generator value telescopes along positive powers. -/
theorem freeCocycle_pow_of_coboundary (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (g : FreeGroup ι) (x : V) (hg : freeCocycle ρ v g = x - ρ g x) (n : ℕ) :
    freeCocycle ρ v (g ^ n) = x - ρ (g ^ n) x := by
  induction n with
  | zero => simp [freeCocycle_one]
  | succ n ih =>
    rw [pow_succ, freeCocycle_mul, ih, hg, map_sub]
    have he : ρ (g ^ n) (ρ g x) = ρ (g ^ n * g) x := by rw [map_mul]; rfl
    rw [he]
    abel

/-- A generator with zero cocycle value has zero value on every positive power. -/
theorem freeCocycle_pow_of_zero (ρ : FreeGroup ι →* AddAut V) (v : ι → V)
    (g : FreeGroup ι) (hg : freeCocycle ρ v g = 0) (n : ℕ) :
    freeCocycle ρ v (g ^ n) = 0 := by
  simpa using freeCocycle_pow_of_coboundary ρ v g 0 (by simpa using hg) n

/-- Equivariant additive maps transport the cocycle determined by generators. -/
theorem freeCocycle_map {W : Type*} [AddCommGroup W]
    (ρ : FreeGroup ι →* AddAut V) (σ : FreeGroup ι →* AddAut W)
    (T : V →+ W) (hT : ∀ g x, T (ρ g x) = σ g (T x)) (v : ι → V)
    (g : FreeGroup ι) : T (freeCocycle ρ v g) = freeCocycle σ (fun i => T (v i)) g := by
  have he := freeCocycle_unique σ (fun i => T (v i)) (fun g => T (freeCocycle ρ v g))
    (by simp only [freeCocycle_one, map_zero])
    (fun g h => by simp only [freeCocycle_mul, map_add, hT])
    (fun i => by simp only [freeCocycle_of])
  exact congrFun he g

end CStarAbsorption
