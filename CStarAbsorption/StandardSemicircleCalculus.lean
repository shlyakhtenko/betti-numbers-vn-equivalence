import CStarAbsorption.IndexedFamilyAbsorption
import CStarAbsorption.FaithfulCyclicNormComparison

/-! Functional calculus derived from the actual standard semicircular moments. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

def HasStandardSemicircleMoments (τ : C →ₗ[ℂ] ℂ) (x : C) : Prop :=
  IsSelfAdjoint x ∧ ∀ n : ℕ,
    τ (x ^ n) = semicircleIntervalComplexIntegral (semicircleComplexCoordinate ^ n)

omit [StarOrderedRing C] in
theorem faithfulState_nontrivial (ψ : FaithfulTracialState C) : Nontrivial C :=
  ⟨⟨0, 1, fun h => zero_ne_one ((map_zero ψ.positiveMap).symm.trans
    ((congrArg ψ.positiveMap h).trans ψ.normalized))⟩⟩

theorem semicircleIntervalComplexIntegral_coordinate_pow (n : ℕ) :
    semicircleIntervalComplexIntegral (semicircleComplexCoordinate ^ n) =
      vacuumFunctional ((semicircularOperator Unit) ^ n) := by
  simpa only [map_pow, semicircularComplexCalculus_coordinate] using
    (semicircularComplexCalculus_vacuum Unit (semicircleComplexCoordinate ^ n)).symm


theorem standardSemicircle_norm_le (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) : ‖x‖ ≤ 2 :=
  letI := faithfulState_nontrivial ψ
  (faithfulState_norm_le_of_operator_moments ψ x (semicircularOperator Unit) (vacuum Unit)
    (vacuum_norm Unit) (fun n => by
      simpa only [hx.1.star_eq, semicircularOperator_selfadjoint Unit,
        ← pow_two, ← pow_mul, vacuumFunctional] using
        (hx.2 (2 * n)).trans (semicircleIntervalComplexIntegral_coordinate_pow (2 * n))))
    |>.trans (semicircularOperator_norm_le Unit)


theorem semicircleIntervalComplexIntegral_even (n : ℕ) :
    semicircleIntervalComplexIntegral (semicircleComplexCoordinate ^ (2 * n)) = (catalan n : ℂ) :=
  (semicircleIntervalComplexIntegral_coordinate_pow (2 * n)).trans (semicircularMoment_even Unit n)

theorem semicircleIntervalComplexIntegral_odd (n : ℕ) (hn : n % 2 = 1) :
    semicircleIntervalComplexIntegral (semicircleComplexCoordinate ^ n) = 0 :=
  (semicircleIntervalComplexIntegral_coordinate_pow n).trans (semicircularMoment_odd Unit n hn)

noncomputable def standardSemicircleSpectrumPoint (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    C(spectrum ℂ x, SemicircleInterval) :=
  letI := faithfulState_nontrivial ψ
  { toFun z := ⟨z.val.re, abs_le.mp ((Complex.abs_re_le_norm z.val).trans
    ((spectrum.norm_le_norm_of_mem z.property).trans (standardSemicircle_norm_le ψ x hx)))⟩
    continuous_toFun := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _ }

noncomputable def standardSemicircleCalculus (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C :=
  letI := hx.1.isStarNormal
  (StarAlgebra.elemental ℂ x).subtype.comp
    ((continuousFunctionalCalculus x : C(spectrum ℂ x, ℂ) →⋆ₐ[ℂ] StarAlgebra.elemental ℂ x).comp
      ((standardSemicircleSpectrumPoint ψ x hx).compStarAlgHom' ℂ ℂ))


theorem standardSemicircleCalculus_coordinate (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    standardSemicircleCalculus ψ x hx semicircleComplexCoordinate = x :=
  letI := hx.1.isStarNormal
  let h : (standardSemicircleSpectrumPoint ψ x hx).compStarAlgHom' ℂ ℂ
      semicircleComplexCoordinate = (ContinuousMap.id ℂ).restrict (spectrum ℂ x) :=
    ContinuousMap.ext (fun z => hx.1.spectrumRestricts.rightInvOn z.property)
  congrArg Subtype.val ((congrArg (continuousFunctionalCalculus x) h).trans
    (continuousFunctionalCalculus_map_id x))


omit [StarOrderedRing C] in
theorem standardSemicircle_polynomial_state (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (p : Polynomial ℂ) :
    ψ.positiveMap (Polynomial.aeval x p) = semicircleIntervalComplexIntegral (intervalComplexPolynomial p) :=
  Polynomial.induction_on' p
    (fun p q hp hq => by simpa only [map_add] using congrArg₂ (fun a b : ℂ => a + b) hp hq)
    (fun n a => by
      simpa only [intervalComplexPolynomial, Polynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul] using
        congrArg (fun z : ℂ => a • z) (hx.2 n))


theorem standardSemicircleCalculus_polynomial (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (p : Polynomial ℂ) :
    standardSemicircleCalculus ψ x hx (intervalComplexPolynomial p) = Polynomial.aeval x p :=
  let h : (standardSemicircleCalculus ψ x hx).toAlgHom.comp intervalComplexPolynomial =
      Polynomial.aeval x := Polynomial.algHom_ext (by
        simpa only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom, intervalComplexPolynomial,
          Polynomial.aeval_X] using standardSemicircleCalculus_coordinate ψ x hx)
  DFunLike.congr_fun h p

theorem standardSemicircleCalculus_state (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x)
    (f : C(SemicircleInterval, ℂ)) :
    ψ.positiveMap (standardSemicircleCalculus ψ x hx f) = semicircleIntervalComplexIntegral f :=
  (intervalComplexPolynomial_dense Unit).induction_on f
    (isClosed_eq ((map_continuous ψ.positiveMap).comp
      (map_continuous (standardSemicircleCalculus ψ x hx))) semicircleIntervalComplexIntegral.continuous)
    (fun p => (congrArg ψ.positiveMap (standardSemicircleCalculus_polynomial ψ x hx p)).trans
      (standardSemicircle_polynomial_state ψ x hx p))

set_option maxHeartbeats 800000 in
theorem freeGroup_semicircular_family_relative_caap {J : Type*} [Countable J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  let l := fun j => standardSemicircleCalculus ψ (X j) (hx j)
  let he : (fun j => l j semicircleComplexCoordinate) = X :=
    funext (fun j => standardSemicircleCalculus_coordinate ψ (X j) (hx j))
  freeGroup_indexed_relative_caap k l ψ hk
    (fun j => standardSemicircleCalculus_state ψ (X j) (hx j))
    ((congrArg (fun Y : J → C => FreeFactorFamily
      (fun a => (indexedFamilyFactorAlgebra k.range Y a).toSubalgebra)
      ψ.positiveMap.toLinearMap) he).mpr hf)
    ((congrArg (fun Y : J → C =>
      (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range Y)).topologicalClosure = ⊤) he).mpr hgen)
    i j hij

set_option maxHeartbeats 800000 in
theorem freeGroup_semicircular_family_trace_isomorphism {J : Type*} [Countable J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    ∃ Φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C,
      ∀ a, ψ.positiveMap (Φ a) = canonicalTrace (FreeGroup ι) a :=
  let l := fun j => standardSemicircleCalculus ψ (X j) (hx j)
  let he : (fun j => l j semicircleComplexCoordinate) = X :=
    funext (fun j => standardSemicircleCalculus_coordinate ψ (X j) (hx j))
  freeGroup_indexed_trace_isomorphism k l ψ hk
    (fun j => standardSemicircleCalculus_state ψ (X j) (hx j))
    ((congrArg (fun Y : J → C => FreeFactorFamily
      (fun a => (indexedFamilyFactorAlgebra k.range Y a).toSubalgebra)
      ψ.positiveMap.toLinearMap) he).mpr hf)
    ((congrArg (fun Y : J → C =>
      (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range Y)).topologicalClosure = ⊤) he).mpr hgen)
    i j hij


omit [PartialOrder C] [StarOrderedRing C] in
theorem hasStandardSemicircleMoments_iff (τ : C →ₗ[ℂ] ℂ) (x : C) :
    HasStandardSemicircleMoments τ x ↔ IsSelfAdjoint x ∧
      (∀ n : ℕ, τ (x ^ (2 * n)) = (catalan n : ℂ)) ∧
      (∀ n : ℕ, n % 2 = 1 → τ (x ^ n) = 0) :=
  ⟨fun h => ⟨h.1,
    fun n => (h.2 (2 * n)).trans (semicircleIntervalComplexIntegral_even n),
    fun n hn => (h.2 n).trans (semicircleIntervalComplexIntegral_odd n hn)⟩,
   fun h => ⟨h.1, fun n => (Nat.mod_two_eq_zero_or_one n).elim
    (fun hn =>
      let he : n = 2 * (n / 2) := by omega
      he.symm ▸ (h.2.1 (n / 2)).trans (semicircleIntervalComplexIntegral_even (n / 2)).symm)
    (fun hn => (h.2.2 n hn).trans (semicircleIntervalComplexIntegral_odd n hn).symm)⟩⟩

end CStarAbsorption
