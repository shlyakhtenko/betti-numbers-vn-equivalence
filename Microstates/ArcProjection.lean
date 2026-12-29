import Microstates.WeightedArcs
import Microstates.CirclePolynomial
import Microstates.Repack

namespace Microstates.ArcProjection
open CStarAbsorption CircleCauchy CircleModel WeightedArcs MeasureTheory Filter
open scoped ComplexOrder Classical
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A}

theorem sum (s : Finset I) {f : I → UnitAddCircle → ℂ} {x : I → A}
    (h : ∀ i, Models τ F (f i) (x i)) :
    Models τ F (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using CirclePolynomial.constant τ F 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact CirclePolynomial.add (h i) ih

def flag (w a : I → ℝ) (i : I) (z : UnitAddCircle) : ℂ :=
  if coord z ∈ tile w a i then 1 else 0

theorem exists_flag (h : Uniform τ F) (c : WickLimit.Complete τ)
    (w a : I → ℝ) (i : I) : ∃ x, Models τ F (flag w a i) x := by
  let f := fun z => (tile w a i).indicator (fun _ => (1 : ℝ)) (coord z)
  have m : Measurable f :=
    (measurable_const.indicator (show MeasurableSet (tile w a i) from
      measurableSet_Ioc)).comp SemicirclePhase.uniform.measurable
  obtain ⟨x,hx,_⟩ := exists_real τ F h c f m 1 zero_le_one
    (.of_forall fun z => by simp [f,Set.indicator]; split <;> simp)
  exact ⟨x,hx.congr (.of_forall fun z => by by_cases e : coord z ∈ tile w a i <;> simp [flag,f,Set.indicator,e])⟩

variable {w a : I → ℝ} {p : I → A}

theorem trace (h : Uniform τ F) (hp : ∀ i, Models τ F (flag w a i) (p i))
    (hw : ∀ i, 0 < w i) (b : ∀ i, 0 ≤ a i ∧ a i + w i ≤ 1) (i : I) :
    τ.positiveMap (p i) = (w i : ℂ) := by
  rw [(hp i).trace h]
  simpa [flag,tile,Set.indicator,Complex.real_smul] using
    integrate (b i).1 (hw i) (b i).2 (fun _ => (1 : ℂ)) measurable_const

theorem blocks [Fintype I] (h : Uniform τ F) (hp : ∀ i, Models τ F (flag w a i) (p i))
    (part : ∀ z, ∃! i, coord z ∈ tile w a i) :
    Repack.Blocks p ∧ ∑ i, p i = 1 := by
  refine ⟨⟨fun i => ?_,fun i j ne => ?_,fun i => ?_⟩,?_⟩
  · exact ((hp i).mul (hp i)).unique (hp i) h
      (.of_forall fun z => by simp [flag])
  · have zero : Models τ F (fun _ => 0) 0 := by
      simpa using CirclePolynomial.constant τ F 0
    apply ((hp i).mul (hp j)).unique zero h
    refine .of_forall fun z => ?_
    by_cases hi : coord z ∈ tile w a i
    · have hj : coord z ∉ tile w a j := fun u => ne ((part z).unique hi u)
      simp [flag,hj]
    · simp [flag,hi]
  · exact (hp i).adjoint.unique (hp i) h (.of_forall fun z => by simp [flag])
  · have one : Models τ F (fun _ => 1) 1 := by
      simpa using CirclePolynomial.constant τ F 1
    apply (sum Finset.univ hp).unique one h
    refine .of_forall fun z => ?_
    obtain ⟨i,hi,hu⟩ := part z
    change ∑ j, flag w a j z = 1
    rw [Finset.sum_eq_single i]
    · simp [flag,hi]
    · intro j _ ne
      simp [flag,show coord z ∉ tile w a j from fun hj => ne (hu j hj)]
    · simp

end
end Microstates.ArcProjection
