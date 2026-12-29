import Microstates.EdgeBound

namespace Microstates.EdgeCalculus
open CStarAbsorption EdgeShift EdgeBound CutJet CutCovariance WickCalculus MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) {p q x : A} {s : ℕ → A} {B : Set A}

omit [Nontrivial A] [StarOrderedRing A] in
theorem normalized (h : Pair p q) (hp : p ∈ B) (hq : q ∈ B)
    (L : CutJet.Law τ.positiveMap.toLinearMap B s (scalar τ.positiveMap.toLinearMap))
    (sa : star (s 0) = s 0) {c : ℂ} (adj : star c = c)
    (cp : c*c*τ.positiveMap p = 1) (cq : c*c*τ.positiveMap q = 1) :
    EdgeBound.Law τ p q (c • edge p q (s 0)) := by
  refine ⟨h,?_,?_,?_⟩
  · change star _ = _
    rw [star_smul,adj,adjoint p q h sa]
  · simp only [mul_smul_comm,edge,add_mul,mul_add,← mul_assoc,h.pp,h.qq,h.pq,h.qp,
      zero_add,add_zero]
  · intro v hv f
    rw [polynomial_vacuum_semicircleMeasure]
    exact EdgeTrace.integral h τ.tracial hp hq L cp cq hv f

theorem continuousTrace (L : EdgeBound.Law τ p q x) {v : A} (hv : v = p ∨ v = q)
    (f : C(SemicircleInterval, ℂ)) :
    τ.positiveMap (v * calcHom L.adj (bound τ L) f) =
      τ.positiveMap v * vacuumFunctional (semicircularComplexCalculus PUnit.{1} f) := by
  refine (intervalComplexPolynomial_dense PUnit.{1}).induction_on f ?_ ?_
  · exact isClosed_eq ((map_continuous τ.positiveMap).comp
      (continuous_const.mul (map_continuous (calcHom L.adj (bound τ L)))))
      (continuous_const.mul ((vacuumFunctionalCLM PUnit.{1}).continuous.comp
        (semicircularComplexCalculus_isometry PUnit.{1}).continuous))
  · intro f
    rw [polynomial, semicircularComplexCalculus_polynomial]
    exact L.poly v hv f

theorem circleTrace (L : EdgeBound.Law τ p q x) {v : A} (hv : v = p ∨ v = q)
    (f : C(UnitAddCircle, ℂ)) :
    τ.positiveMap (v * circle L.adj (bound τ L) f) =
      τ.positiveMap v * ∫ z : UnitAddCircle, f z := by
  let g : C(ℝ, ℂ) := ⟨fun z => f (SemicirclePhase.phase z),
    f.continuous.comp SemicirclePhase.continuous_phase⟩
  change τ.positiveMap (v * calcHom L.adj (bound τ L)
    (g.restrict (Set.Icc (-2 : ℝ) 2))) = _
  rw [continuousTrace τ L hv,semicircularComplexCalculus_vacuum_restrict,
    ← SemicirclePhase.haar.map_eq,integral_map SemicirclePhase.haar.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
  rfl

end
end Microstates.EdgeCalculus
