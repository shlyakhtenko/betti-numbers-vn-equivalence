import FreeComplements.Operator.LocallyIndicable
import FreeComplements.Group.FoxEvaluation
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Nonzero free-group polynomials act injectively on the group Hilbert space

Blueprint AZ06, via the actual Nielsen–Schreier theorem and AZ05.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

theorem freeGroup_generators_nonempty [IsFreeGroup G] [Nontrivial G] :
    Nonempty (IsFreeGroup.Generators G) := by
  by_contra hn
  have hhom : MonoidHom.id G = (1 : G →* G) :=
    IsFreeGroup.ext_hom (fun a => (hn ⟨a⟩).elim)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (DFunLike.congr_fun hhom g)

theorem freeGroup_exists_surjective_integer [IsFreeGroup G] [Nontrivial G] :
    ∃ φ : G →* Multiplicative ℤ, Function.Surjective φ := by
  obtain ⟨a⟩ := freeGroup_generators_nonempty (G := G)
  let φ : G →* Multiplicative ℤ := IsFreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have ht : φ (IsFreeGroup.of a) = Multiplicative.ofAdd 1 := IsFreeGroup.lift_of _ a
  refine ⟨φ, ?_⟩
  intro z
  exact ⟨IsFreeGroup.of a ^ Multiplicative.toAdd z,
    integerCoset_zpow_degree φ (IsFreeGroup.of a) ht (Multiplicative.toAdd z)⟩

theorem freeGroup_locallyIndicable [IsFreeGroup G] : LocallyIndicable G := by
  intro H _ hH
  letI hnontrivial : Nontrivial H := (H.nontrivial_iff_ne_bot).mpr hH
  exact freeGroup_exists_surjective_integer (G := H)

theorem freeGroup_convolution_injective [IsFreeGroup G] (p : G →₀ ℂ) (hp : p ≠ 0) :
    Function.Injective (groupRingConvolution p) :=
  groupRingConvolution_injective_of_locallyIndicable freeGroup_locallyIndicable p hp

omit [Group G] in
theorem freeGroup_finiteConvolution_injective {I : Type*} [DecidableEq I]
    (p : FreeGroup I →₀ ℂ) (hp : p ≠ 0) : Function.Injective (finiteConvolution p) :=
  freeGroup_convolution_injective p hp

noncomputable def groupPolynomialAdjoint (p : G →₀ ℂ) : G →₀ ℂ :=
  (p.mapRange star (star_zero ℂ)).mapDomain Inv.inv

theorem groupPolynomialAdjoint_ne_zero (p : G →₀ ℂ) (hp : p ≠ 0) :
    groupPolynomialAdjoint p ≠ 0 := by
  intro h
  apply hp
  apply Finsupp.mapRange_injective star (star_zero ℂ) star_injective
  apply Finsupp.mapDomain_injective inv_injective
  simpa only [Finsupp.mapRange_zero, Finsupp.mapDomain_zero] using h

theorem groupRingConvolution_adjoint (p : G →₀ ℂ) :
    (groupRingConvolution p).adjoint = groupRingConvolution (groupPolynomialAdjoint p) := by
  rw [groupPolynomialAdjoint, groupRingConvolution_mapDomain]
  simp only [groupRingConvolution, Finsupp.sum, map_sum, map_smulₛₗ,
    leftRegularOperator_adjoint, Finsupp.support_mapRange_of_injective _ _ star_injective,
    Finsupp.mapRange_apply]
  rfl


theorem freeGroup_convolution_adjoint_injective [IsFreeGroup G]
    (p : G →₀ ℂ) (hp : p ≠ 0) : Function.Injective (groupRingConvolution p).adjoint := by
  rw [groupRingConvolution_adjoint]
  exact freeGroup_convolution_injective _ (groupPolynomialAdjoint_ne_zero p hp)

noncomputable def integerGroupPolynomial (p : MonoidAlgebra ℤ G) : G →₀ ℂ :=
  Finsupp.mapRange (fun n : ℤ => (n : ℂ)) (Int.cast_zero) p

theorem integerGroupPolynomial_ne_zero (p : MonoidAlgebra ℤ G) (hp : p ≠ 0) :
    integerGroupPolynomial p ≠ 0 := by
  intro h
  apply hp
  apply Finsupp.ext
  intro g
  have he := congrArg (fun q : G →₀ ℂ => q g) h
  change (p g : ℂ) = 0 at he
  exact Int.cast_eq_zero.mp he

theorem groupRingRegular_eq_convolution (p : MonoidAlgebra ℤ G) :
    groupRingRegular p = groupRingConvolution (integerGroupPolynomial p) := by
  change p.sum (fun g c => (c : GroupHilbert G →L[ℂ] GroupHilbert G) *
    leftRegularOperator g) = _
  rw [integerGroupPolynomial, groupRingConvolution]
  rw [Finsupp.sum_mapRange_index (h := fun g (c : ℂ) => c • leftRegularOperator g)
    (fun g => zero_smul ℂ (leftRegularOperator g))]
  simp only [Int.cast_smul_eq_zsmul, zsmul_eq_mul]

theorem freeGroup_groupRingRegular_injective [IsFreeGroup G]
    (p : MonoidAlgebra ℤ G) (hp : p ≠ 0) : Function.Injective (groupRingRegular p) := by
  rw [groupRingRegular_eq_convolution]
  exact freeGroup_convolution_injective _ (integerGroupPolynomial_ne_zero p hp)

theorem freeGroup_groupRingRegular_adjoint_injective [IsFreeGroup G]
    (p : MonoidAlgebra ℤ G) (hp : p ≠ 0) : Function.Injective (groupRingRegular p).adjoint := by
  rw [groupRingRegular_eq_convolution]
  exact freeGroup_convolution_adjoint_injective _ (integerGroupPolynomial_ne_zero p hp)

end FreeComplements
