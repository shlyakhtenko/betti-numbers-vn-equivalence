import CStarAbsorption.StandardSemicircleHaar
import CStarAbsorption.HaarCircleCalculus

/-! Circle functional calculus inside the actual semicircular Haar algebra. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

noncomputable def standardHaarCircleCalculus (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] C :=
  (standardSemicircleCalculus ψ x hx).comp
    (semicircleIntervalHaarMap.compStarAlgHom' ℂ ℂ)

theorem standardHaarCircleCalculus_fourier (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    standardHaarCircleCalculus ψ x hx (fourier n) = standardSemicircleHaar ψ x hx n := rfl

theorem standardSemicircleHaar_nat_mem_haar_elemental (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) :
    standardSemicircleHaar ψ x hx (n : ℤ) ∈
      StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, standardSemicircleHaar_zero] using
      (StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1)).one_mem
  | succ n ih =>
    simpa only [Nat.cast_succ, standardSemicircleHaar_add] using
      (StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1)).mul_mem ih
        (StarAlgebra.elemental.self_mem ℂ _)

theorem standardSemicircleHaar_mem_haar_elemental (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    standardSemicircleHaar ψ x hx n ∈
      StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1) := by
  cases n with
  | ofNat n => exact standardSemicircleHaar_nat_mem_haar_elemental ψ x hx n
  | negSucc n =>
    simpa only [← standardSemicircleHaar_neg] using
      star_mem
        (standardSemicircleHaar_nat_mem_haar_elemental ψ x hx (n + 1))

theorem standardHaarCircleCalculus_mem_elemental (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (f : C(UnitAddCircle, ℂ)) :
    standardHaarCircleCalculus ψ x hx f ∈
      StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1) := by
  let B := StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1)
  have hD : (@fourierSubalgebra (1 : ℝ)) ≤ B.comap (standardHaarCircleCalculus ψ x hx) :=
    show Algebra.adjoin ℂ (Set.range (@fourier (1 : ℝ))) ≤
      (B.comap (standardHaarCircleCalculus ψ x hx)).toSubalgebra from
      Algebra.adjoin_le (fun _ ⟨n, hn⟩ => hn ▸ standardSemicircleHaar_mem_haar_elemental ψ x hx n)
  exact (StarSubalgebra.topologicalClosure_minimal hD
    ((StarAlgebra.elemental.isClosed ℂ (standardSemicircleHaar ψ x hx 1)).preimage
      (map_continuous (standardHaarCircleCalculus ψ x hx))))
    ((congrArg (fun S : StarSubalgebra ℂ C(UnitAddCircle, ℂ) => f ∈ S)
      (@fourierSubalgebra_closure_eq_top (1 : ℝ) _)).mpr (show f ∈ (⊤ : StarSubalgebra ℂ _) from trivial))

noncomputable def standardSemicircleCutoff (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) : C :=
  standardHaarCircleCalculus ψ x hx (semicircleCircleCutoffComplex n)

theorem standardSemicircleCutoff_mem_haar_elemental (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) :
    standardSemicircleCutoff ψ x hx n ∈
      StarAlgebra.elemental ℂ (standardSemicircleHaar ψ x hx 1) :=
  standardHaarCircleCalculus_mem_elemental ψ x hx _

theorem semicircleCircleCutoffComplex_norm_le (n : ℕ) :
    ‖semicircleCircleCutoffComplex n‖ ≤ 2 := by
  exact (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 2)).mpr (fun z => by
    simpa only [semicircleCircleCutoffComplex, ContinuousMap.coe_mk, Complex.norm_real,
      Real.norm_eq_abs] using semicircleCircleCutoff_abs_le n z)

theorem standardSemicircleCutoff_norm_le (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) :
    ‖standardSemicircleCutoff ψ x hx n‖ ≤ 2 :=
  (NonUnitalStarAlgHom.norm_apply_le (standardHaarCircleCalculus ψ x hx) _).trans
    (semicircleCircleCutoffComplex_norm_le n)

theorem standardSemicircleCutoff_real_calculus (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℕ) :
    standardSemicircleCutoff ψ x hx n =
      standardSemicircleRealCalculus ψ x hx (semicircleCutoffFunction n) := rfl

end CStarAbsorption
