import Microstates.CircleModel

namespace Microstates.CirclePolynomial
open CircleModel Filter MeasureTheory CStarAbsorption CircleCauchy
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A}
    {f g : UnitAddCircle → ℂ} {x y : A}

theorem constant (τ : FaithfulTracialState A) (F : D →⋆ₐ[ℂ] A) (c : ℂ) :
    Models τ F (fun _ => c) (algebraMap ℂ A c) := by
  rw [← F.commutes c]
  exact continuous τ F (algebraMap ℂ D c)

theorem add (a : Models τ F f x) (b : Models τ F g y) :
    Models τ F (fun z => f z + g z) (x+y) := by
  obtain ⟨u,M,bu,tu,ru⟩ := a
  obtain ⟨v,N,bv,tv,rv⟩ := b
  refine ⟨fun n => u n + v n, M+N, fun n => (norm_add_le _ _).trans
    (add_le_add (bu n) (bv n)), ?_, ?_⟩
  · filter_upwards [tu,tv] with z hu hv
    exact hu.add hv
  · simpa only [map_add] using ru.add rv

theorem power (a : Models τ F f x) (n : ℕ) :
    Models τ F (fun z => f z ^ n) (x^n) := by
  induction n with
  | zero => simpa using constant τ F 1
  | succ n ih => simp only [pow_succ]; exact ih.mul a

theorem eval (a : Models τ F f x) (p : Polynomial ℂ) :
    Models τ F (fun z => p.eval (f z)) (Polynomial.aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ b c => simp only [Polynomial.eval_add, map_add]; exact add b c
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    exact (constant τ F c).mul (power a n)

theorem real {u : UnitAddCircle → ℝ} (a : Models τ F (fun z => (u z : ℂ)) x)
    (h : Uniform τ F) : IsSelfAdjoint x := by
  exact a.adjoint.unique a h (Eventually.of_forall fun z => by simp)

theorem standard {u : UnitAddCircle → ℝ} (a : Models τ F (fun z => (u z : ℂ)) x)
    (h : Uniform τ F) (hu : MeasurePreserving u volume semicircleMeasure) :
    WickChain.Standard τ.positiveMap.toLinearMap x := by
  refine ((WickMoments.iff_polynomial (τ := τ.positiveMap.toLinearMap) (x := x)).mpr ?_).2
  intro p
  change τ.positiveMap _ = _
  rw [(eval a p).trace h, polynomial_vacuum_semicircleMeasure, ← hu.map_eq,
    integral_map hu.measurable.aemeasurable
      (show Continuous (fun z : ℝ => p.eval (z : ℂ)) by fun_prop).aestronglyMeasurable]

end
end Microstates.CirclePolynomial
