import FreeComplements.Operator.SupportCompression
import FreeComplements.Operator.CutoffNormBounds

/-! # P07: the small-singular-value estimate for arbitrary operator products -/

namespace FreeComplements
open CStarAbsorption
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def modulusCutoff (V : VonNeumannAlgebra H)
    (T : V.toStarSubalgebra) (t : ℝ) : V.toStarSubalgebra :=
  ⟨closedCutoffLimit (operatorModulus T.val) t,
    closedCutoffLimit_mem V _ (operatorModulus_mem V T.val T.property) t⟩

theorem modulusCutoff_isStarProjection (V : VonNeumannAlgebra H)
    (T : V.toStarSubalgebra) (t : ℝ) : IsStarProjection (modulusCutoff V T t).val :=
  ⟨closedCutoffLimit_sq _ (operatorModulus_nonneg T.val) t,
    closedCutoffLimit_adjoint _ t⟩

theorem tracial_small_singular_values_product (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (C D : V.toStarSubalgebra)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    τ (modulusCutoff V (C * D) (s * t / 2)) ≤
      τ (modulusCutoff V D s) + τ (modulusCutoff V C t) := by
  let d := modulusCutoff V D s
  let f := modulusCutoff V C t
  let e : V.toStarSubalgebra := 1 - d
  let q := modulusCutoff V (C * D) (s * t / 2)
  have hd : IsStarProjection d.val := modulusCutoff_isStarProjection V D s
  have he : IsStarProjection e.val := hd.one_sub
  have hf : IsStarProjection f.val := modulusCutoff_isStarProjection V C t
  have hq : IsStarProjection q.val := modulusCutoff_isStarProjection V (C * D) _
  obtain ⟨p, hp, hpe, hfp, htrace⟩ := exists_trace_retained_projection V τ hpos hτ D e f he hf
  have hep : e.val * p.val = p.val := (hp.le_iff_mul_eq_right he).mp hpe
  have hdp : d.val * p.val = 0 := by
    change (1 - d.val) * p.val = p.val at hep
    rw [sub_mul, one_mul] at hep
    exact sub_eq_self.mp hep
  have hdis : Disjoint p.val.range q.val.range := by
    apply operator_product_cutoff_disjoint C.val D.val hs ht
    · rintro x ⟨y, rfl⟩
      exact congrArg (fun A : H →L[ℂ] H => A y) hdp
    · rintro x ⟨y, rfl⟩
      exact congrArg (fun A : V.toStarSubalgebra => A.val y) hfp
  have hsum := finiteTrace_disjoint_projection_le V τ hpos hτ q p hq hp hdis.symm
  have hb : τ q ≤ τ 1 - τ p := (le_sub_iff_add_le).mpr hsum
  calc
    τ q ≤ τ 1 - τ p := hb
    _ ≤ τ 1 - (τ e - τ f) := sub_le_sub le_rfl htrace
    _ = τ d + τ f := by simp only [e, map_sub]; abel
end FreeComplements
