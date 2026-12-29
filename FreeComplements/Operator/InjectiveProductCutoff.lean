import FreeComplements.Operator.SmallSpectralMass
import FreeComplements.Operator.ProductCutoff
import FreeComplements.Operator.TraceGramContinuous
import FreeComplements.Operator.ClosedCutoffNormal
import FreeComplements.Operator.ClosedCutoffSqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # P08: small spectral mass after an injective positive coordinate -/

namespace FreeComplements
open CStarAbsorption Complementation Filter
open scoped ComplexOrder
variable {G : Type*} [Group G]

noncomputable local instance transferOperatorOrder (G : Type*) [Group G] :
    PartialOrder (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instLoewnerPartialOrder

noncomputable local instance transferOperatorStarOrder (G : Type*) [Group G] :
    StarOrderedRing (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instStarOrderedRing

noncomputable def groupVonNeumannTrace (G : Type*) [Group G] :
    (groupVonNeumannAlgebra G).toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun X := groupVectorFunctionalCLM G X.val
  map_add' X Y := by simp
  map_smul' c X := by simp

theorem groupVonNeumannTrace_apply (X : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    groupVonNeumannTrace G X = groupVectorFunctionalCLM G X.val := rfl

theorem groupVonNeumannTrace_positive (X : (groupVonNeumannAlgebra G).toStarSubalgebra)
    (hX : 0 ≤ X) : 0 ≤ groupVonNeumannTrace G X := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive X.val).mp hX
  exact Complex.nonneg_iff.mpr ⟨hp.re_inner_nonneg_right _,
    (hp.toLinearMap.isSymmetric.im_inner_self_apply _).symm⟩

theorem groupVonNeumannTrace_tracial (X Y : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    groupVonNeumannTrace G (X * Y) = groupVonNeumannTrace G (Y * X) :=
  groupVectorFunctional_tracial X.property Y.property

theorem groupVonNeumannTrace_normal
    (U : ℕ → (groupVonNeumannAlgebra G).toStarSubalgebra)
    (S : (groupVonNeumannAlgebra G).toStarSubalgebra)
    (hp : ∀ j, 0 ≤ U j) (hm : Monotone U) (hS : IsLUB (Set.range U) S) :
    Tendsto (fun j => groupVonNeumannTrace G (U j)) atTop
      (nhds (groupVonNeumannTrace G S)) := by
  have ht := vonNeumann_positive_tendsto_isLUB (groupVonNeumannAlgebra G) U S hp hm hS
  exact strong_sequence_vector_functional _ _ ht (groupDelta (1 : G))


theorem group_modulusCutoff_trace_eq_leftGram
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) {t : ℝ} (ht : 0 < t) :
    groupVectorFunctionalCLM G (closedCutoffLimit (operatorModulus T.val) t) =
      groupVectorFunctionalCLM G (closedCutoffLimit (T.val * star T.val) (t ^ 2)) := by
  have he := tracialFunctional_gram_closedCutoff (groupVonNeumannAlgebra G)
    (groupVonNeumannTrace G) groupVonNeumannTrace_positive groupVonNeumannTrace_tracial
    groupVonNeumannTrace_normal T (t ^ 2)
  change groupVectorFunctionalCLM G (closedCutoffLimit (T.val * star T.val) (t ^ 2)) =
    groupVectorFunctionalCLM G (closedCutoffLimit (star T.val * T.val) (t ^ 2)) at he
  change groupVectorFunctionalCLM G (closedCutoffLimit (CFC.sqrt (star T.val * T.val)) t) = _
  exact (congrArg (groupVectorFunctionalCLM G)
    (closedCutoffLimit_sqrt (star T.val * T.val) (star_mul_self_nonneg T.val) ht)).trans he.symm

theorem operatorModulus_of_nonneg (D : GroupHilbert G →L[ℂ] GroupHilbert G) (hD : 0 ≤ D) :
    operatorModulus D = D := by
  change CFC.sqrt (star D * D) = D
  rw [(IsSelfAdjoint.of_nonneg hD).star_eq, ← pow_two, CFC.sqrt_sq D hD]

noncomputable def normalizedAmplifyingOperator (a h : G) (m : ℕ) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  (Real.sqrt (m : ℝ))⁻¹ • amplifyingOperator a h m

theorem normalizedAmplifyingOperator_mem_vonNeumann (a h : G) (m : ℕ) :
    normalizedAmplifyingOperator a h m ∈ groupVonNeumannAlgebra G := by
  apply reducedGroupAlgebra_le_vonNeumann G
  unfold normalizedAmplifyingOperator
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact StarSubalgebra.smul_mem (reducedGroupAlgebra G) (amplifyingOperator_mem_reduced a h m) _

theorem normalizedAmplifyingOperator_leftGram (a h : G) (m : ℕ) :
    normalizedAmplifyingOperator a h m * star (normalizedAmplifyingOperator a h m) =
      normalizedAmplifyingSquare a h m := by
  unfold normalizedAmplifyingOperator normalizedAmplifyingSquare
  rw [show star ((Real.sqrt (m : ℝ))⁻¹ • amplifyingOperator a h m) =
    (Real.sqrt (m : ℝ))⁻¹ • star (amplifyingOperator a h m) by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul]
      simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ))]

theorem sqrt_operator_injective (A : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hA : 0 ≤ A) (hi : Function.Injective A) :
    Function.Injective (CFC.sqrt A : GroupHilbert G →L[ℂ] GroupHilbert G) := by
  intro x y hxy
  apply hi
  rw [← CFC.sqrt_mul_sqrt_self A hA]
  change CFC.sqrt A (CFC.sqrt A x) = CFC.sqrt A (CFC.sqrt A y)
  rw [hxy]


theorem group_injective_positive_cutoff_small (A : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hA : 0 ≤ A) (hi : Function.Injective A) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ (groupVectorFunctionalCLM G (closedCutoffLimit A s)).re < ε := by
  have hz := closedCutoffLimit_zero_of_injective A hA hi
  have ht (x : GroupHilbert G) :
      Tendsto (fun j : ℕ => closedCutoffLimit A (1 / ((j : ℝ) + 1)) x)
        atTop (nhds (0 : GroupHilbert G)) := by
    simpa only [hz] using closedCutoffLimit_reciprocal_tendsto_zero A hA x
  have hv := strong_sequence_vector_functional _ 0 ht (groupDelta (1 : G))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hv
  have hr' : Tendsto (fun j : ℕ => (groupVectorFunctionalCLM G
      (closedCutoffLimit A (1 / ((j : ℝ) + 1)))).re) atTop (nhds 0) := by
    simpa using hr
  obtain ⟨j, hj⟩ := (hr'.eventually (eventually_lt_nhds hε)).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj⟩

theorem normalizedAmplifyingOperator_eventually_small_modulus (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (groupVectorFunctionalCLM G (closedCutoffLimit
        (operatorModulus (normalizedAmplifyingOperator a h m)) t)).re < ε := by
  obtain ⟨d, hd, _, m₀, hm₀⟩ := normalizedAmplifyingSquare_eventually_small_cutoff a h hpair ε hε
  refine ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, m₀, ?_⟩
  intro m hm
  let C : (groupVonNeumannAlgebra G).toStarSubalgebra :=
    ⟨normalizedAmplifyingOperator a h m, normalizedAmplifyingOperator_mem_vonNeumann a h m⟩
  have he := group_modulusCutoff_trace_eq_leftGram C (Real.sqrt_pos.mpr hd)
  change groupVectorFunctionalCLM G
    (closedCutoffLimit (operatorModulus (normalizedAmplifyingOperator a h m)) (Real.sqrt d)) =
    groupVectorFunctionalCLM G (closedCutoffLimit
      (normalizedAmplifyingOperator a h m * star (normalizedAmplifyingOperator a h m))
      ((Real.sqrt d) ^ 2)) at he
  rw [normalizedAmplifyingOperator_leftGram, Real.sq_sqrt hd.le] at he
  rw [he]
  exact hm₀ m hm


omit [Group G] in
theorem real_smul_star_groupOperator (c : ℝ) (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    star (c • T) = c • star T := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), star_smul]
  simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]

noncomputable def normalizedAmplifyingSandwich (a h : G)
    (A : GroupHilbert G →L[ℂ] GroupHilbert G) (m : ℕ) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  (m : ℝ)⁻¹ • (amplifyingOperator a h m * A * star (amplifyingOperator a h m))

theorem normalizedAmplifyingOperator_sandwich (a h : G)
    (A : GroupHilbert G →L[ℂ] GroupHilbert G) (m : ℕ) :
    normalizedAmplifyingOperator a h m * A * star (normalizedAmplifyingOperator a h m) =
      normalizedAmplifyingSandwich a h A m := by
  unfold normalizedAmplifyingOperator normalizedAmplifyingSandwich
  rw [real_smul_star_groupOperator]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ))]

theorem normalizedAmplifyingSandwich_sqrt_gram (a h : G)
    (A : GroupHilbert G →L[ℂ] GroupHilbert G) (hA : 0 ≤ A) (m : ℕ) :
    (normalizedAmplifyingOperator a h m * CFC.sqrt A) *
      star (normalizedAmplifyingOperator a h m * CFC.sqrt A) =
        normalizedAmplifyingSandwich a h A m := by
  rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq]
  calc
    _ = normalizedAmplifyingOperator a h m * (CFC.sqrt A * CFC.sqrt A) *
        star (normalizedAmplifyingOperator a h m) := by simp only [mul_assoc]
    _ = _ := by rw [CFC.sqrt_mul_sqrt_self A hA, normalizedAmplifyingOperator_sandwich]

theorem normalizedAmplifyingSandwich_eventually_small_cutoff (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (A : (groupVonNeumannAlgebra G).toStarSubalgebra) (hA : 0 ≤ A.val)
    (hi : Function.Injective A.val) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (groupVectorFunctionalCLM G
        (closedCutoffLimit (normalizedAmplifyingSandwich a h A.val m) d)).re < ε := by
  let V := groupVonNeumannAlgebra G
  let D : V.toStarSubalgebra := ⟨CFC.sqrt A.val, vonNeumann_sqrt_mem V A.val A.property hA⟩
  have hD : 0 ≤ D.val := CFC.sqrt_nonneg A.val
  have hiD : Function.Injective D.val := sqrt_operator_injective A.val hA hi
  obtain ⟨s, hs, hsmallD⟩ := group_injective_positive_cutoff_small D.val hD hiD
    (ε / 2) (by positivity)
  obtain ⟨t, ht, m₀, hsmallC⟩ := normalizedAmplifyingOperator_eventually_small_modulus
    a h hpair (ε / 2) (by positivity)
  refine ⟨(s * t / 2) ^ 2, by positivity, m₀, ?_⟩
  intro m hm
  let C : V.toStarSubalgebra :=
    ⟨normalizedAmplifyingOperator a h m, normalizedAmplifyingOperator_mem_vonNeumann a h m⟩
  have hp := tracial_small_singular_values_product V (groupVonNeumannTrace G)
    groupVonNeumannTrace_positive groupVonNeumannTrace_tracial C D hs ht
  have hp' := (Complex.le_def.mp hp).1
  change (groupVectorFunctionalCLM G
    (closedCutoffLimit (operatorModulus (C.val * D.val)) (s * t / 2))).re ≤
    (groupVectorFunctionalCLM G (closedCutoffLimit (operatorModulus D.val) s)).re +
      (groupVectorFunctionalCLM G (closedCutoffLimit (operatorModulus C.val) t)).re at hp'
  rw [operatorModulus_of_nonneg D.val hD] at hp'
  have he := group_modulusCutoff_trace_eq_leftGram (C * D) (by positivity : 0 < s * t / 2)
  change groupVectorFunctionalCLM G
    (closedCutoffLimit (operatorModulus (C.val * D.val)) (s * t / 2)) =
      groupVectorFunctionalCLM G
        (closedCutoffLimit ((C.val * D.val) * star (C.val * D.val)) ((s * t / 2) ^ 2)) at he
  have hg : (C.val * D.val) * star (C.val * D.val) =
      normalizedAmplifyingSandwich a h A.val m :=
    normalizedAmplifyingSandwich_sqrt_gram a h A.val hA m
  rw [hg] at he
  rw [he] at hp'
  have hc := hsmallC m hm
  change (groupVectorFunctionalCLM G (closedCutoffLimit (operatorModulus C.val) t)).re < ε / 2 at hc
  linarith


theorem matrixProjection_diagonal_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I (groupVonNeumannAlgebra G).toStarSubalgebra)
    (hP : IsStarProjection P) (j : I) : 0 ≤ (P j j).val := by
  have heP : star P * P = P := by
    rw [hP.isSelfAdjoint.star_eq]
    exact hP.isIdempotentElem
  calc
    0 ≤ ∑ k : I, star (P k j).val * (P k j).val :=
      Finset.sum_nonneg (fun _ _ => star_mul_self_nonneg _)
    _ = (P j j).val := by
      have he := congrArg
        (fun M : Matrix I I (groupVonNeumannAlgebra G).toStarSubalgebra => (M j j).val) heP
      simpa [Matrix.mul_apply, Matrix.star_apply] using he

/-- P08 for the actual diagonal coordinate of a matrix projection over L(G). -/
theorem matrixProjection_amplifying_eventually_small_cutoff {I : Type*}
    [Fintype I] [DecidableEq I] (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (P : Matrix I I (groupVonNeumannAlgebra G).toStarSubalgebra)
    (hP : IsStarProjection P) (j : I) (hi : Function.Injective (P j j).val)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (groupVectorFunctionalCLM G
        (closedCutoffLimit (normalizedAmplifyingSandwich a h (P j j).val m) d)).re < ε := by
  exact normalizedAmplifyingSandwich_eventually_small_cutoff a h hpair (P j j)
    (matrixProjection_diagonal_nonneg P hP j) hi ε hε


theorem normalizedAmplifyingSandwich_nonneg (a h : G)
    (A : GroupHilbert G →L[ℂ] GroupHilbert G) (hA : 0 ≤ A) (m : ℕ) :
    0 ≤ normalizedAmplifyingSandwich a h A m := by
  rw [← normalizedAmplifyingSandwich_sqrt_gram a h A hA m]
  exact mul_star_self_nonneg _

theorem normalizedAmplifyingSandwich_mem_vonNeumann (a h : G)
    (A : (groupVonNeumannAlgebra G).toStarSubalgebra) (m : ℕ) :
    normalizedAmplifyingSandwich a h A.val m ∈ groupVonNeumannAlgebra G := by
  rw [← normalizedAmplifyingOperator_sandwich]
  exact (groupVonNeumannAlgebra G).toStarSubalgebra.mul_mem
    ((groupVonNeumannAlgebra G).toStarSubalgebra.mul_mem
      (normalizedAmplifyingOperator_mem_vonNeumann a h m) A.property)
    ((groupVonNeumannAlgebra G).toStarSubalgebra.star_mem'
      (normalizedAmplifyingOperator_mem_vonNeumann a h m))
end FreeComplements
