import FreeComplements.Group.FreePair
import FreeComplements.Group.CyclicCentralizer
import Mathlib.GroupTheory.SemidirectProduct
namespace FreeComplements

/-- Integer translation acts by actual free-group basis automorphisms. -/
def freeIntegerShift : Multiplicative ℤ →* MulAut (FreeGroup ℤ) where
  toFun k := FreeGroup.freeGroupCongr (Equiv.addLeft k.toAdd)
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro i
    simp [FreeGroup.freeGroupCongr]
  map_mul' := by
    intro a b
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro i
    simp [FreeGroup.freeGroupCongr, MulAut.mul_apply, add_assoc]

/-- Evaluate the integer-indexed conjugates of x by g. -/
def integerConjugateLift {G : Type*} [Group G] (g x : G) : FreeGroup ℤ →* G :=
  FreeGroup.lift (fun j : ℤ => g ^ j * x * g ^ (-j))

/-- A semidirect-product homomorphism detecting each abstract conjugate independently. -/
def freeConjugateDetector : FreeGroup Bool →*
    SemidirectProduct (FreeGroup ℤ) (Multiplicative ℤ) freeIntegerShift :=
  FreeGroup.lift (fun b : Bool => cond b
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
    (SemidirectProduct.inl (FreeGroup.of (0 : ℤ))))

/-- Conjugate evaluation followed by the detector is the injective first-factor inclusion. -/
theorem freeConjugateDetector_comp :
    freeConjugateDetector.comp
      (integerConjugateLift (FreeGroup.of true) (FreeGroup.of false)) =
      SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  intro j
  simp only [MonoidHom.comp_apply, integerConjugateLift, FreeGroup.lift_apply_of,
    map_mul, map_zpow, freeConjugateDetector, Bool.cond_true, Bool.cond_false]
  simp only [← map_zpow (SemidirectProduct.inr (φ := freeIntegerShift)), zpow_neg]
  rw [← SemidirectProduct.inl_aut]
  simp [freeIntegerShift, FreeGroup.freeGroupCongr, ← ofAdd_zsmul]

/-- The abstract integer conjugate family freely generates. -/
theorem freeGroup_integerConjugateLift_injective : Function.Injective
    (integerConjugateLift (FreeGroup.of true) (FreeGroup.of false)) := by
  have hi : Function.Injective (freeConjugateDetector.comp
      (integerConjugateLift (FreeGroup.of true) (FreeGroup.of false))) := by
    rw [freeConjugateDetector_comp]
    exact SemidirectProduct.inl_injective
  exact fun a b hab => hi (congrArg freeConjugateDetector hab)

/-- Conjugate evaluation commutes with group homomorphisms. -/
theorem integerConjugateLift_comp {G H : Type*} [Group G] [Group H]
    (f : G →* H) (g x : G) :
    f.comp (integerConjugateLift g x) = integerConjugateLift (f g) (f x) := by
  apply FreeGroup.ext_hom
  intro j
  simp [integerConjugateLift]

/-- The integer conjugates of any noncommuting free-group pair freely generate. -/
theorem integerConjugateLift_injective_of_not_commute {I : Type*} {g x : FreeGroup I}
    (hc : ¬ Commute g x) : Function.Injective (integerConjugateLift g x) := by
  let f := FreeGroup.lift (fun b : Bool => cond b g x)
  have he : f.comp (integerConjugateLift (FreeGroup.of true) (FreeGroup.of false)) =
      integerConjugateLift g x := by
    simpa [f] using integerConjugateLift_comp f (FreeGroup.of true) (FreeGroup.of false)
  rw [← he]
  exact (freeGroup_pair_lift_injective hc).comp freeGroup_integerConjugateLift_injective

/-- A root-free element and an element outside its cyclic subgroup give free conjugates. -/
theorem integerConjugateLift_injective_of_rootFree {I : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) :
    Function.Injective (integerConjugateLift g x) := by
  apply integerConjugateLift_injective_of_not_commute
  intro hc
  apply hx
  rw [← freeGroup_rootFree_centralizer hg, Subgroup.mem_centralizer_singleton_iff]
  exact hc.symm

/-- Every subfamily of conjugates with distinct integer indices freely generates. -/
theorem conjugateSubfamilyLift_injective {I J : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) (k : J → ℤ)
    (hk : Function.Injective k) :
    Function.Injective (FreeGroup.lift (fun j => g ^ k j * x * g ^ (-k j))) := by
  have he : FreeGroup.lift (fun j => g ^ k j * x * g ^ (-k j)) =
      (integerConjugateLift g x).comp (FreeGroup.map k) := by
    apply FreeGroup.ext_hom
    intro j
    simp [integerConjugateLift]
  rw [he]
  exact (integerConjugateLift_injective_of_rootFree hg hx).comp (FreeGroup.map_injective hk)

/-- The conjugates indexed from one through N freely generate, including the empty case. -/
theorem finiteConjugateLift_injective {I : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) (N : ℕ) :
    Function.Injective (FreeGroup.lift
      (fun j : Fin N => g ^ ((j : ℤ) + 1) * x * g ^ (-((j : ℤ) + 1)))) := by
  apply conjugateSubfamilyLift_injective hg hx
  intro a b he
  apply Fin.ext
  change (a.val : ℤ) + 1 = (b.val : ℤ) + 1 at he
  omega
end FreeComplements
