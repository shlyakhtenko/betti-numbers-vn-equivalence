import FreeComplements.Analysis.FiniteCoreLocalSeries
import CStarAbsorption.LocalFlowSubdivision

/-!
# Global isometric trace-preserving maps from finite-core series

Actual local radius maps have proved zero/composition laws on the whole ambient
C*-algebra. Subdivision constructs actual global maps with addition, inverse,
onto star equivalences, isometry and trace. Radius/summability are internal data;
the final finite-generated endpoint must derive them from actual generators.
-/

namespace FreeComplements
open CStarAbsorption
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
variable (τ : FaithfulTracialState C) (S : StarSubalgebra ℂ C)
  (hS : DenseRange S.subtype) (D : S →ₗ[ℂ] S)
  (hD : ∀ a b, D (a * b) = a * D b + D a * b)
  (hstar : ∀ a, D (star a) = star (D a))
  (htrace : ∀ a, τ.positiveMap (D a : C) = 0)
  (r : ℝ)
  (hsum : ∀ a : S, ∀ z : ℂ, ‖z‖ < r →
    Summable (fun k => ‖(z ^ k / (k.factorial : ℂ)) • (D : S → S)^[k] a‖))

noncomputable def finiteCoreRadiusMap (t : ℝ) : C →⋆ₐ[ℂ] C := by
  classical
  exact if h : |t| < r then
    finiteCoreLocalExtension τ S hS D hD hstar htrace t
      (fun a => hsum a (t : ℂ) (by simpa using h))
    else StarAlgHom.id ℂ C

theorem finiteCoreRadiusMap_apply (t : ℝ) (ht : |t| < r) (a : S) :
    finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum t (a : C) =
      ambientDerivationSeries D (finiteCoreInclusion S) (t : ℂ) a := by
  rw [finiteCoreRadiusMap, dif_pos ht]
  exact finiteCoreLocalExtension_apply τ S hS D hD hstar htrace t _ a

theorem finiteCoreRadiusMap_isometry (t : ℝ) :
    Isometry (finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum t) := by
  classical
  unfold finiteCoreRadiusMap
  split
  · exact finiteCoreLocalExtension_isometry τ S hS D hD hstar htrace t _
  · exact isometry_id

theorem finiteCoreRadiusMap_trace (t : ℝ) (a : C) :
    τ.positiveMap (finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum t a) =
      τ.positiveMap a := by
  classical
  unfold finiteCoreRadiusMap
  split
  · exact finiteCoreLocalExtension_trace τ S hS D hD hstar htrace t _ a
  · rfl

theorem finiteCoreRadiusMap_zero (hr : 0 < r) (a : C) :
    finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum 0 a = a := by
  refine hS.induction_on a ?_ ?_
  · exact isClosed_eq
      (finiteCoreRadiusMap_isometry τ S hS D hD hstar htrace r hsum 0).continuous
      continuous_id
  · intro b
    change finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum 0 (b : C) = (b : C)
    rw [finiteCoreRadiusMap_apply τ S hS D hD hstar htrace r hsum 0 (by simpa using hr)]
    exact ambientDerivationSeries_at_zero D (finiteCoreInclusion S) b

theorem finiteCoreRadiusMap_comp (s t : ℝ) (hst : |s| + |t| < r) (a : C) :
    finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum t
      (finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum s a) =
        finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum (s + t) a := by
  have hs : |s| < r := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg t)) hst
  have ht : |t| < r := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg s)) hst
  have hst' : |s + t| < r := lt_of_le_of_lt (abs_add_le s t) hst
  simp only [finiteCoreRadiusMap, dif_pos hs, dif_pos ht, dif_pos hst']
  apply finiteCoreLocalExtension_comp τ S hS D hD hstar htrace s t _ _ _ _ a
  intro b
  have h := hsum b ((|s| + |t| : ℝ) : ℂ) (by
    simpa only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t))] using hst)
  simpa only [norm_smul, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t)), Module.End.pow_apply] using h

local notation "β₀" => finiteCoreRadiusMap τ S hS D hD hstar htrace r hsum
variable (hr : 0 < r)

include hr in
theorem finiteCoreRadiusMap_zero_hom : β₀ 0 = 1 := by
  apply DFunLike.ext
  intro a
  exact finiteCoreRadiusMap_zero τ S hS D hD hstar htrace r hsum hr a

theorem finiteCoreRadiusMap_add_hom (s t : ℝ) (hst : |s| + |t| < r) :
    β₀ (s + t) = β₀ s * β₀ t := by
  apply DFunLike.ext
  intro a
  have h := finiteCoreRadiusMap_comp τ S hS D hD hstar htrace r hsum t s
    (by simpa only [add_comm] using hst) a
  simpa only [add_comm] using h.symm

noncomputable def finiteCoreGlobalMap (t : ℝ) : C →⋆ₐ[ℂ] C :=
  globalizeLocalFlow β₀ r hr t

local notation "α₀" => finiteCoreGlobalMap τ S hS D hD hstar htrace r hsum hr

theorem finiteCoreGlobalMap_add (s t : ℝ) : α₀ (s + t) = α₀ s * α₀ t :=
  globalizeLocalFlow_add β₀ r hr
    (finiteCoreRadiusMap_zero_hom τ S hS D hD hstar htrace r hsum hr)
    (finiteCoreRadiusMap_add_hom τ S hS D hD hstar htrace r hsum) s t

theorem finiteCoreGlobalMap_local (t : ℝ) (ht : |t| < r) : α₀ t = β₀ t :=
  globalizeLocalFlow_local β₀ r hr
    (finiteCoreRadiusMap_zero_hom τ S hS D hD hstar htrace r hsum hr)
    (finiteCoreRadiusMap_add_hom τ S hS D hD hstar htrace r hsum) t ht

theorem finiteCoreGlobalMap_zero : α₀ 0 = 1 :=
  globalizeLocalFlow_zero β₀ r hr
    (finiteCoreRadiusMap_zero_hom τ S hS D hD hstar htrace r hsum hr)
    (finiteCoreRadiusMap_add_hom τ S hS D hD hstar htrace r hsum)

theorem finiteCoreGlobalMap_neg_cancel (t : ℝ) (a : C) : α₀ (-t) (α₀ t a) = a := by
  have h := globalizeLocalFlow_neg_mul β₀ r hr
    (finiteCoreRadiusMap_zero_hom τ S hS D hD hstar htrace r hsum hr)
    (finiteCoreRadiusMap_add_hom τ S hS D hD hstar htrace r hsum) t
  exact congrArg (fun f : C →⋆ₐ[ℂ] C => f a) h

theorem finiteCoreGlobalMap_cancel_neg (t : ℝ) (a : C) : α₀ t (α₀ (-t) a) = a := by
  simpa only [neg_neg] using
    finiteCoreGlobalMap_neg_cancel τ S hS D hD hstar htrace r hsum hr (-t) a

noncomputable def finiteCoreGlobalEquiv (t : ℝ) : C ≃⋆ₐ[ℂ] C :=
  StarAlgEquiv.ofBijective (α₀ t)
    ⟨Function.LeftInverse.injective
      (finiteCoreGlobalMap_neg_cancel τ S hS D hD hstar htrace r hsum hr t),
      fun a => ⟨α₀ (-t) a,
        finiteCoreGlobalMap_cancel_neg τ S hS D hD hstar htrace r hsum hr t a⟩⟩

theorem finiteCoreGlobalMap_isometry (t : ℝ) : Isometry (α₀ t) := by
  have hp (f : C →⋆ₐ[ℂ] C) (hf : Isometry f) :
      ∀ n : ℕ, Isometry (fun a : C => (f ^ n) a) := by
    intro n
    induction n with
    | zero => exact isometry_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hf
  exact hp _ (finiteCoreRadiusMap_isometry τ S hS D hD hstar htrace r hsum _) _

theorem finiteCoreGlobalMap_trace (t : ℝ) (a : C) :
    τ.positiveMap (α₀ t a) = τ.positiveMap a := by
  have hp (f : C →⋆ₐ[ℂ] C) (hf : ∀ b, τ.positiveMap (f b) = τ.positiveMap b) :
      ∀ n : ℕ, ∀ b, τ.positiveMap ((f ^ n) b) = τ.positiveMap b := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      rw [pow_succ]
      change τ.positiveMap ((f ^ n) (f b)) = τ.positiveMap b
      rw [ih, hf]
  exact hp _ (finiteCoreRadiusMap_trace τ S hS D hD hstar htrace r hsum _) _ a

end FreeComplements
