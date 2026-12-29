import Microstates.ArcSample

namespace Microstates.ArcWick
open CStarAbsorption CircleCauchy CircleModel WeightedArcs MeasureTheory Filter ArcProjection
  ArcSample CornerWick
open scoped ComplexOrder Classical
noncomputable section
variable {I A : Type} [Fintype I] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A}
    {w a : I → ℝ} {p : I → A} {x : A}

theorem scaled (h : Uniform τ F) (hp : ∀ i, Models τ F (flag w a i) (p i))
    (hx : Models τ F (fun z => (signal w a z : ℂ)) x)
    (hw : ∀ i, 0 < w i) (b : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 1)
    (part : ∀ z, ∃! i, coord z ∈ tile w a i) (i : I) (k : ℕ) :
    Models τ F (fun z => (Real.sqrt (w i) : ℂ)^k *
      (flag w a i z * (semicircularPolynomial k).eval (draw w a i z : ℂ)))
      (q p τ.positiveMap.toLinearMap x i k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [q,semicircularPolynomial] using hp i
  | one =>
    rw [q]
    apply ((hp i).mul hx).congr
    refine .of_forall fun z => ?_
    by_cases e : coord z ∈ tile w a i
    · simp [flag,e,value part e,semicircularPolynomial]
    · simp [flag,e]
  | more k u v =>
    have t : τ.positiveMap.toLinearMap (p i) = (w i : ℂ) :=
      ArcProjection.trace h hp hw b i
    rw [q,t,Algebra.smul_def]
    apply ((v.mul hx).sub ((CirclePolynomial.constant τ F (w i)).mul u)).congr
    refine .of_forall fun z => ?_
    by_cases e : coord z ∈ tile w a i
    · simp only [flag,if_pos e,value part e,Complex.ofReal_mul,semicircularPolynomial,
        Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,one_mul]
      have sqr : (Real.sqrt (w i) : ℂ)^2 = (w i : ℂ) := by
        exact_mod_cast Real.sq_sqrt (hw i).le
      rw [pow_add _ k 2, sqr, pow_succ]
      ring_nf
      all_goals try rw [sqr]
      all_goals ring
    · simp [flag,e]

theorem centered (h : Uniform τ F) (hp : ∀ i, Models τ F (flag w a i) (p i))
    (hx : Models τ F (fun z => (signal w a z : ℂ)) x)
    (hw : ∀ i, 0 < w i) (b : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 1)
    (part : ∀ z, ∃! i, coord z ∈ tile w a i) :
    Centered p τ.positiveMap.toLinearMap x := by
  intro i k
  change τ.positiveMap _ = 0
  rw [(scaled h hp hx hw b part i (k+1)).trace h,integral_const_mul,law hw b]
  have z : vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1})
      (semicircularPolynomial (k+1))) = 0 := wickOperator_centered PUnit.{1} k
  rw [z,smul_zero,mul_zero]

end
end Microstates.ArcWick
