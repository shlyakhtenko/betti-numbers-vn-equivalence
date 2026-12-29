import Microstates.TraceClip
import Microstates.ProductOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-! Self-adjoint representatives in a C*-algebra quotient, including the
quotient from bounded sequences to a tracial ultrapower. -/
namespace Microstates.QuotientLift
open scoped ENNReal Microstates.ProductOrder
noncomputable section
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem continuous (q : A →⋆ₐ[ℂ] B) : Continuous q := by
  have h : LipschitzWith 1 q := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le q _
  exact h.continuous

theorem lift (q : A →⋆ₐ[ℂ] B) (hq : Function.Surjective q)
    {x : B} (hx : IsSelfAdjoint x) :
    ∃ y : A, IsSelfAdjoint y ∧ ‖y‖ ≤ ‖x‖ ∧ q y = x := by
  obtain ⟨a,ha⟩ := hq x
  let b := (2 : ℂ)⁻¹ • (a + star a)
  have hb : IsSelfAdjoint b := by simp [b,IsSelfAdjoint,star_smul,add_comm]
  have he : q b = x := by
    unfold b
    rw [map_smul,map_add,map_star,ha,hx.star_eq,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  let f := fun t : ℝ => min ‖x‖ (max (-‖x‖) t)
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨cfc f b,?_,?_,?_⟩
  · exact cfc_predicate f b
  · apply norm_cfc_le (norm_nonneg x)
    intro t _
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min (neg_le_self (norm_nonneg _)) (le_max_left _ _),min_le_left _ _⟩
  · rw [q.map_cfc f b hf.continuousOn (continuous q) hb (by rwa [he]),he]
    refine (cfc_congr (a := x) (g := fun t : ℝ => t) ?_).trans (cfc_id' ℝ x hx)
    intro t ht
    have hn : ‖t‖ ≤ ‖x‖ := by
      obtain h | h := subsingleton_or_nontrivial B
      · simp [spectrum.of_subsingleton] at ht
      exact spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs,abs_le] at hn
    exact (congrArg (min ‖x‖) (max_eq_right hn.1)).trans (min_eq_right hn.2)

abbrev Seq (A : Type*) [CStarAlgebra A] := lp (fun _ : ℕ => A) ∞

theorem sequence [Nontrivial A] (q : Seq A →⋆ₐ[ℂ] B) (hq : Function.Surjective q)
    {x : B} (hx : IsSelfAdjoint x) :
    ∃ y : Seq A, q y = x ∧ ∀ k, IsSelfAdjoint (y k) ∧ ‖y k‖ ≤ ‖x‖ := by
  obtain ⟨y,hy,hb,e⟩ := lift q hq hx
  exact ⟨y,e,fun k => ⟨congrArg (fun z : Seq A => z k) hy.star_eq,
    (lp.norm_apply_le_norm ENNReal.top_ne_zero y k).trans hb⟩⟩

end
end Microstates.QuotientLift
